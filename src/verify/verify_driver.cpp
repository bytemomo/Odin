#include "verify_api.hpp"
#include "vir.hpp"
#include "cache.hpp"
#include "diag.hpp"
#include "lower.hpp"
#include "vcgen.hpp"
#include "smt_z3.hpp"
#include "model_check.hpp"
#include "z3_dyn.hpp"

#include <atomic>
#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <string>
#include <vector>

#if defined(_WIN32)
#include <direct.h>
#include <sys/stat.h>
#else
#include <pthread.h>
#include <sys/stat.h>
#include <sys/types.h>
#endif

namespace odin_verify {
namespace vir {
namespace driver_impl {

static std::string odin_string_to_std(String s) {
	if (s.text == nullptr || s.len <= 0) {
		return std::string();
	}
	return std::string((const char *)s.text, (size_t)s.len);
}

static bool has_any_strict_file(Checker *c) {
	if (c == nullptr || c->parser == nullptr) {
		return false;
	}
	Parser *p = c->parser;
	for (isize i = 0; i < p->packages.count; i++) {
		AstPackage *pkg = p->packages[i];
		if (pkg == nullptr) continue;
		for (isize j = 0; j < pkg->files.count; j++) {
			AstFile *f = pkg->files[j];
			if (verify_file_strict(f)) {
				return true;
			}
		}
	}
	return false;
}

static bool program_needs_z3(const Program &prog) {
	for (size_t i = 0; i < prog.funcs.size(); i++) {
		const Func &fn = prog.funcs[i];
		if (fn.kind == FN_SPEC || fn.is_trusted) {
			continue;
		}
		if (fn.kind == FN_PROC || fn.kind == FN_PROOF) {
			return true;
		}
		if (fn.kind == FN_MODEL && fn.model_cfg.is_bmc) {
			return true;
		}
	}
	return false;
}

static void print_report(const DiagReport &report) {
	if (global_verify_config.format == VerifyFormat_Json) {
		diag_print_json(report);
	} else {
		diag_print_text(report);
	}
}

static void ensure_dir_exists(const std::string &dir) {
	if (dir.empty()) return;
	std::string cur;
	cur.reserve(dir.size());
	size_t i = 0;
	if (dir[0] == '/' || dir[0] == '\\') {
		cur.push_back(dir[0]);
		i = 1;
	}
	for (; i < dir.size(); i++) {
		char ch = dir[i];
		if (ch == '/' || ch == '\\') {
			if (!cur.empty()) {
#if defined(_WIN32)
				_mkdir(cur.c_str());
#else
				mkdir(cur.c_str(), 0755);
#endif
			}
			cur.push_back(ch);
		} else {
			cur.push_back(ch);
		}
	}
#if defined(_WIN32)
	_mkdir(cur.c_str());
#else
	mkdir(cur.c_str(), 0755);
#endif
}

} // namespace driver_impl
} // namespace vir
} // namespace odin_verify

gb_internal int verify_run_checker(Checker *c) {
	using namespace odin_verify::vir;

	std::string cache_dir = driver_impl::odin_string_to_std(global_verify_config.cache_dir);
	std::string z3_path = driver_impl::odin_string_to_std(global_verify_config.z3_path);
	std::string dump_smt_dir = driver_impl::odin_string_to_std(global_verify_config.dump_smt_dir);

	DiagReport report;
	Program prog;
	std::vector<std::string> lower_errors;

	bool lower_ok = lower_program(c, &global_verify_state, &prog, &lower_errors);
	if (!lower_ok || !lower_errors.empty()) {
		if (lower_errors.empty()) {
			lower_errors.push_back("failed to lower program to verification IR");
		}
		for (size_t i = 0; i < lower_errors.size(); i++) {
			CheckResult r;
			r.status = CHECK_ERROR;
			r.obligation.kind = OB_ASSERT;
			r.obligation.label = "lowering";
			r.message = lower_errors[i];
			diag_add(&report, r);
		}
		driver_impl::print_report(report);
		return 1;
	}

	odin_verify::z3::Api z3api;
	bool needs_z3 = driver_impl::program_needs_z3(prog);
	if (needs_z3) {
		if (!odin_verify::z3::load_z3(&z3api, z3_path)) {
			CheckResult r;
			r.status = CHECK_ERROR;
			r.obligation.kind = OB_ASSERT;
			r.obligation.label = "z3";
			r.message = z3api.load_error.empty() ? std::string("failed to load libz3") : z3api.load_error;
			diag_add(&report, r);
			driver_impl::print_report(report);
			return 1;
		}
		report.z3_version = z3api.version_str;
	}

	uint32_t timeout_ms = global_verify_config.timeout_ms > 0 ? global_verify_config.timeout_ms : 5000U;
	bool any_strict = driver_impl::has_any_strict_file(c);
	char flags_buf[128];
	snprintf(flags_buf, sizeof(flags_buf), "timeout_ms=%u;strict=%d", timeout_ms, any_strict ? 1 : 0);
	std::string flags_digest = sha256_hex(std::string(flags_buf));

	if (!dump_smt_dir.empty()) {
		driver_impl::ensure_dir_exists(dump_smt_dir);
	}

	SmtOptions smt_opts;
	smt_opts.timeout_ms = timeout_ms;
	smt_opts.dump_smt_dir = dump_smt_dir;

	bool use_cache = !global_verify_config.no_cache && !cache_dir.empty();
	std::string z3_ver_key = z3api.loaded ? z3api.version_str : std::string("none");
	uint32_t dump_index = 0;

	struct PendingFunc {
		size_t                   func_idx;
		std::string              proc_name;
		std::string              cache_key;
		bool                     from_cache;
		uint32_t                 cached_vcs;
		bool                     is_model;
		std::vector<VC>          vcs;
		std::vector<CheckResult> results;
	};

	struct VcJob {
		const odin_verify::z3::Api *z3api;
		const Program *             prog;
		const VC *                  vc;
		const SmtOptions *          smt_opts;
		uint32_t                    dump_idx;
		CheckResult *               out;
	};

	auto vc_worker = [](void *data) -> isize {
		VcJob *job = (VcJob *)data;
		*job->out = smt_check_vc(*job->z3api, *job->prog, *job->vc, *job->smt_opts, job->dump_idx);
		return 0;
	};

	std::vector<PendingFunc> pending;
	pending.reserve(prog.funcs.size());
	size_t total_vc_jobs = 0;

	for (size_t i = 0; i < prog.funcs.size(); i++) {
		const Func &fn = prog.funcs[i];
		if (fn.kind == FN_SPEC || fn.is_trusted) {
			continue;
		}
		PendingFunc pf;
		pf.func_idx = i;
		pf.proc_name = fn.qualified_name.empty() ? fn.name : fn.qualified_name;
		pf.from_cache = false;
		pf.cached_vcs = 0;
		pf.is_model = (fn.kind == FN_MODEL);
		if (use_cache) {
			pf.cache_key = cache_key_for_func(prog, fn, z3_ver_key, flags_digest);
			uint32_t cached_vcs = 0;
			if (cache_lookup(cache_dir, pf.cache_key, &cached_vcs)) {
				pf.from_cache = true;
				pf.cached_vcs = cached_vcs;
			}
		}
		if (!pf.from_cache && !pf.is_model) {
			generate_vcs(prog, fn, &pf.vcs);
			pf.results.resize(pf.vcs.size());
			total_vc_jobs += pf.vcs.size();
		}
		pending.push_back(std::move(pf));
	}

	std::vector<VcJob> jobs;
	jobs.reserve(total_vc_jobs);
	for (size_t i = 0; i < pending.size(); i++) {
		PendingFunc &pf = pending[i];
		if (pf.from_cache || pf.is_model) continue;
		for (size_t j = 0; j < pf.vcs.size(); j++) {
			VcJob job;
			job.z3api = &z3api;
			job.prog = &prog;
			job.vc = &pf.vcs[j];
			job.smt_opts = &smt_opts;
			job.dump_idx = dump_index++;
			job.out = &pf.results[j];
			jobs.push_back(job);
		}
	}

	struct VcQueue {
		VcJob *             jobs;
		size_t              count;
		std::atomic<size_t> next;
	};

	isize pool_threads = global_thread_pool.threads.count;
	size_t max_workers = pool_threads > 12 ? 12 : (pool_threads > 1 ? (size_t)pool_threads : 1);
	if (jobs.size() >= 8 && max_workers > 1) {
		size_t num_workers = jobs.size() < max_workers ? jobs.size() : max_workers;
		VcQueue queue;
		queue.jobs = jobs.data();
		queue.count = jobs.size();
		queue.next.store(0, std::memory_order_relaxed);
#if defined(_WIN32)
		auto win_worker = [](void *data) -> isize {
			VcQueue *q = (VcQueue *)data;
			for (;;) {
				size_t k = q->next.fetch_add(1, std::memory_order_relaxed);
				if (k >= q->count) break;
				VcJob *job = &q->jobs[k];
				*job->out = smt_check_vc(*job->z3api, *job->prog, *job->vc, *job->smt_opts, job->dump_idx);
			}
			return 0;
		};
		TaskGroup vc_group = {};
		for (size_t c_idx = 0; c_idx < num_workers; c_idx++) {
			thread_pool_add_task(&vc_group, win_worker, &queue);
		}
		thread_pool_wait(&vc_group);
#else
		auto pthread_trampoline = [](void *data) -> void * {
			VcQueue *q = (VcQueue *)data;
			for (;;) {
				size_t k = q->next.fetch_add(1, std::memory_order_relaxed);
				if (k >= q->count) break;
				VcJob *job = &q->jobs[k];
				*job->out = smt_check_vc(*job->z3api, *job->prog, *job->vc, *job->smt_opts, job->dump_idx);
			}
			return nullptr;
		};
		pthread_attr_t attr;
		pthread_attr_init(&attr);
		pthread_attr_setstacksize(&attr, 32U * 1024U * 1024U);
		std::vector<pthread_t> threads(num_workers);
		std::vector<bool> started(num_workers, false);
		size_t any_started = 0;
		for (size_t c_idx = 0; c_idx < num_workers; c_idx++) {
			if (pthread_create(&threads[c_idx], &attr, pthread_trampoline, &queue) == 0) {
				started[c_idx] = true;
				any_started++;
			}
		}
		pthread_attr_destroy(&attr);
		if (any_started == 0) {
			pthread_trampoline(&queue);
		}
		for (size_t c_idx = 0; c_idx < num_workers; c_idx++) {
			if (started[c_idx]) {
				pthread_join(threads[c_idx], nullptr);
			}
		}
#endif
	} else {
		for (size_t k = 0; k < jobs.size(); k++) {
			vc_worker(&jobs[k]);
		}
	}

	for (size_t i = 0; i < pending.size(); i++) {
		PendingFunc &pf = pending[i];
		const Func &fn = prog.funcs[pf.func_idx];
		if (pf.from_cache) {
			for (uint32_t k = 0; k < pf.cached_vcs; k++) {
				CheckResult cached;
				cached.status = CHECK_PROVED;
				cached.from_cache = true;
				cached.obligation.kind = pf.is_model ? OB_MODEL_CHECK : OB_POST;
				cached.obligation.proc_name = pf.proc_name;
				cached.obligation.pos = fn.pos;
				cached.obligation.label = "cached";
				diag_add(&report, cached);
			}
			continue;
		}
		if (pf.is_model) {
			if (fn.model_cfg.is_bmc) {
				pf.results = mc_run_bmc(z3api, prog, fn, smt_opts);
			} else {
				pf.results = mc_run_explicit(prog, fn);
			}
		}

		bool all_proved = true;
		for (size_t j = 0; j < pf.results.size(); j++) {
			if (pf.results[j].status != CHECK_PROVED) {
				all_proved = false;
			}
			diag_add(&report, pf.results[j]);
		}

		if (all_proved && use_cache) {
			cache_store(cache_dir, pf.cache_key, (uint32_t)pf.results.size());
		}
	}

	driver_impl::print_report(report);

	if (z3api.loaded) {
		odin_verify::z3::unload_z3(&z3api);
	}

	return report.ok() ? 0 : 1;
}
