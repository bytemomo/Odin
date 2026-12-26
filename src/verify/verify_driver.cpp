#include "verify_api.hpp"
#include "vir.hpp"
#include "cache.hpp"
#include "diag.hpp"
#include "lower.hpp"
#include "vcgen.hpp"
#include "smt_z3.hpp"
#include "z3_dyn.hpp"

#include <algorithm>
#include <atomic>
#include <errno.h>
#include <mutex>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <string>
#include <thread>
#include <vector>

#if defined(_WIN32)
#include <direct.h>
#include <sys/stat.h>
#else
#include <dirent.h>
#include <pthread.h>
#include <sys/stat.h>
#include <sys/types.h>
#if defined(__linux__)
#include <malloc.h>
#endif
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

static bool is_recursive_pure_ghost_spec(const Func &fn) {
	if (!fn.is_pure_ghost_spec() || !fn.spec_body) return false;
	std::vector<const Expr *> stk;
	std::unordered_set<const Expr *> vis;
	stk.push_back(fn.spec_body.get());
	while (!stk.empty()) {
		const Expr *cur = stk.back();
		stk.pop_back();
		if (!cur || !vis.insert(cur).second) continue;
		if (cur->kind == EX_SPEC_CALL && cur->field_or_callee == fn.name) {
			return true;
		}
		for (size_t i = 0; i < cur->args.size(); i++) {
			if (cur->args[i]) stk.push_back(cur->args[i].get());
		}
	}
	return false;
}

static bool program_needs_z3(const Program &prog) {
	for (size_t i = 0; i < prog.funcs.size(); i++) {
		const Func &fn = prog.funcs[i];
		if (!fn.is_target || fn.is_trusted) {
			continue;
		}
		if (fn.is_pure_ghost_spec() && !is_recursive_pure_ghost_spec(fn)) {
			continue;
		}
		return true;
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

static bool ends_with(const std::string &s, const char *suffix) {
	size_t slen = strlen(suffix);
	if (s.size() < slen) return false;
	return s.compare(s.size() - slen, slen, suffix) == 0;
}

static std::string trim_ws(const std::string &s) {
	size_t lo = 0;
	while (lo < s.size() && (s[lo] == ' ' || s[lo] == '\t' || s[lo] == '\r' || s[lo] == '\n')) lo++;
	size_t hi = s.size();
	while (hi > lo && (s[hi - 1] == ' ' || s[hi - 1] == '\t' || s[hi - 1] == '\r' || s[hi - 1] == '\n')) hi--;
	return s.substr(lo, hi - lo);
}

static bool file_build_tag_excludes_host(const std::string &build_line) {
	std::string rest = trim_ws(build_line.substr(7));
	if (rest.empty()) return false;
	if (rest.find("!ignore") != std::string::npos) return false;
	if (rest == "ignore" || rest.find("ignore ") == 0) return true;
#if defined(__linux__)
	const char *host_os = "linux";
#elif defined(__APPLE__)
	const char *host_os = "darwin";
#elif defined(_WIN32)
	const char *host_os = "windows";
#else
	const char *host_os = "linux";
#endif
	const char *other_oses[] = {"windows", "darwin", "freebsd", "openbsd", "netbsd", "haiku", "wasi", "js", "orca", "freestanding", "linux"};
	bool mentions_any_os = false;
	bool mentions_host = false;
	bool negates_host = false;
	size_t pos = 0;
	while (pos < rest.size()) {
		while (pos < rest.size() && (rest[pos] == ' ' || rest[pos] == '\t' || rest[pos] == ',')) pos++;
		size_t start = pos;
		while (pos < rest.size() && rest[pos] != ' ' && rest[pos] != '\t' && rest[pos] != ',') pos++;
		if (pos <= start) break;
		std::string tok = rest.substr(start, pos - start);
		bool neg = false;
		if (!tok.empty() && tok[0] == '!') {
			neg = true;
			tok = tok.substr(1);
		}
		if (tok == host_os) {
			if (neg) negates_host = true;
			else mentions_host = true;
			mentions_any_os = true;
		} else {
			for (size_t i = 0; i < sizeof(other_oses) / sizeof(other_oses[0]); i++) {
				if (tok == other_oses[i]) {
					if (!neg) mentions_any_os = true;
					break;
				}
			}
		}
	}
	if (negates_host) return true;
	if (mentions_any_os && !mentions_host) return true;
	return false;
}

static bool file_has_active_verify_tag(const std::string &filepath) {
	FILE *fp = fopen(filepath.c_str(), "rb");
	if (!fp) return false;
	char buf[512];
	bool has_verify = false;
	bool excluded = false;
	for (int line_no = 0; line_no < 16; line_no++) {
		if (!fgets(buf, sizeof(buf), fp)) break;
		std::string line = trim_ws(std::string(buf));
		if (line.empty()) continue;
		if (line.rfind("package ", 0) == 0 || line.rfind("package\t", 0) == 0) break;
		if (line == "#+verify" || line.rfind("#+verify ", 0) == 0 || line.rfind("#+verify\t", 0) == 0) {
			has_verify = true;
		} else if (line.rfind("#+build ", 0) == 0 || line.rfind("#+build\t", 0) == 0) {
			if (file_build_tag_excludes_host(line)) {
				excluded = true;
			}
		}
	}
	fclose(fp);
	return has_verify && !excluded;
}

#if !defined(_WIN32)
static void discover_tree_rec(const std::string &dir, std::vector<std::string> *out) {
	DIR *dp = opendir(dir.c_str());
	if (!dp) return;
	std::vector<std::string> subdirs;
	bool has_verified_file = false;
	struct dirent *ent = nullptr;
	while ((ent = readdir(dp)) != nullptr) {
		const char *name = ent->d_name;
		if (name[0] == '.') continue;
		std::string full = dir;
		if (!full.empty() && full[full.size() - 1] != '/') full.push_back('/');
		full += name;
		struct stat st;
		if (stat(full.c_str(), &st) != 0) continue;
		if (S_ISDIR(st.st_mode)) {
			subdirs.push_back(full);
		} else if (S_ISREG(st.st_mode)) {
			std::string fname(name);
			if (ends_with(fname, ".odin") && !ends_with(fname, "_test.odin")) {
				if (!has_verified_file && file_has_active_verify_tag(full)) {
					has_verified_file = true;
				}
			}
		}
	}
	closedir(dp);
	if (has_verified_file) {
		out->push_back(dir);
	}
	std::sort(subdirs.begin(), subdirs.end());
	for (size_t i = 0; i < subdirs.size(); i++) {
		discover_tree_rec(subdirs[i], out);
	}
}
#endif

} // namespace driver_impl
} // namespace vir
} // namespace odin_verify

gb_internal bool verify_discover_tree_packages(String root_dir, String *init_out, Array<String> *extra_out) {
	std::string root = odin_verify::vir::driver_impl::odin_string_to_std(root_dir);
	if (root.empty()) {
		gb_printf_err("-verify-tree requires a directory path\n");
		return false;
	}
	std::vector<std::string> pkgs;
#if !defined(_WIN32)
	odin_verify::vir::driver_impl::discover_tree_rec(root, &pkgs);
#else
	gb_printf_err("-verify-tree is currently supported on POSIX hosts\n");
	return false;
#endif
	if (pkgs.empty()) {
		gb_printf_err("verify: no #+verify packages found under '%s'\n", root.c_str());
		return false;
	}
	std::sort(pkgs.begin(), pkgs.end());
	pkgs.erase(std::unique(pkgs.begin(), pkgs.end()), pkgs.end());

	*init_out = copy_string(permanent_allocator(), make_string((const u8 *)pkgs[0].data(), (isize)pkgs[0].size()));
	for (size_t i = 1; i < pkgs.size(); i++) {
		String s = copy_string(permanent_allocator(), make_string((const u8 *)pkgs[i].data(), (isize)pkgs[i].size()));
		array_add(extra_out, s);
	}
	return true;
}

gb_internal int verify_run_checker(Checker *c) {
	using namespace odin_verify::vir;
#if defined(__linux__)
	mallopt(M_MMAP_THRESHOLD, 64 * 1024);
	mallopt(M_TRIM_THRESHOLD, 64 * 1024);
#if defined(M_ARENA_MAX)
	mallopt(M_ARENA_MAX, 2);
#endif
#endif

	std::string cache_dir = driver_impl::odin_string_to_std(global_verify_config.cache_dir);
	std::string z3_path = driver_impl::odin_string_to_std(global_verify_config.z3_path);
	std::string dump_smt_dir = driver_impl::odin_string_to_std(global_verify_config.dump_smt_dir);

	DiagReport report;
	report.keep_proved_results = (global_verify_config.format == VerifyFormat_Json);
	Program prog;
	std::vector<std::string> lower_errors;
	LowerSession lower_sess;

	bool lower_ok = lower_session_begin(&lower_sess, c, &global_verify_state, &prog, &lower_errors);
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

	unsigned int hw = std::thread::hardware_concurrency();
	if (hw == 0) hw = 4;
	size_t max_workers = global_verify_config.threads > 0
		? (size_t)global_verify_config.threads
		: (size_t)(hw > 4 ? 4 : hw);
	if (max_workers < 1) max_workers = 1;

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
		uint32_t mem_mb = global_verify_config.mem_mb > 0 ? global_verify_config.mem_mb : 512U;
		if (z3api.global_param_set) {
			uint64_t total_mem_mb = (uint64_t)mem_mb * (uint64_t)max_workers;
			if (total_mem_mb > 8192ULL) total_mem_mb = 8192ULL;
			char mbuf[32];
			snprintf(mbuf, sizeof(mbuf), "%llu", (unsigned long long)total_mem_mb);
			z3api.global_param_set("memory_max_size", mbuf);
		}
	}

	uint32_t timeout_ms = global_verify_config.timeout_ms > 0 ? global_verify_config.timeout_ms : 60000U;
	uint32_t rlimit = global_verify_config.rlimit > 0 ? global_verify_config.rlimit : 60000000U;

	if (!dump_smt_dir.empty()) {
		driver_impl::ensure_dir_exists(dump_smt_dir);
	}

	SmtOptions smt_opts;
	smt_opts.timeout_ms = timeout_ms;
	smt_opts.rlimit = rlimit;
	smt_opts.dump_smt_dir = dump_smt_dir;

	bool use_cache = !global_verify_config.no_cache && !cache_dir.empty();
	bool keep_proved = report.keep_proved_results;
	std::string z3_ver_key = z3api.loaded ? z3api.version_str : std::string("none");

	struct FuncTask {
		size_t                   func_idx;
		std::string              proc_name;
		std::string              cache_key;
		size_t                   weight;
		bool                     from_cache;
		uint32_t                 cached_vcs;
		uint32_t                 proved_vcs;
		uint64_t                 proved_ms;
		std::vector<CheckResult> results;
	};

	std::vector<FuncTask> tasks;
	size_t initial_func_count = prog.funcs.size();
	tasks.reserve(initial_func_count);
	for (size_t i = 0; i < initial_func_count; i++) {
		Func &fn = prog.funcs[i];
		if (!fn.is_target || fn.is_trusted || (fn.is_pure_ghost_spec() && !odin_verify::vir::driver_impl::is_recursive_pure_ghost_spec(fn))) {
			fn.body.reset();
			continue;
		}
		FuncTask ft;
		ft.func_idx = i;
		ft.proc_name = fn.qualified_name.empty() ? fn.name : fn.qualified_name;
		ft.weight = 0;
		ft.from_cache = false;
		ft.cached_vcs = 0;
		ft.proved_vcs = 0;
		ft.proved_ms = 0;
		tasks.push_back(std::move(ft));
	}

	auto stmt_weight = [](const StmtPtr &root) -> size_t {
		if (!root) return 0;
		std::vector<const Stmt *> stk;
		stk.push_back(root.get());
		size_t count = 0;
		while (!stk.empty()) {
			const Stmt *s = stk.back();
			stk.pop_back();
			if (!s) continue;
			count++;
			for (size_t i = 0; i < s->body.size(); i++) stk.push_back(s->body[i].get());
			for (size_t i = 0; i < s->else_body.size(); i++) stk.push_back(s->else_body[i].get());
		}
		return count;
	};

	std::vector<size_t> uncached;
	uncached.reserve(tasks.size());

	for (size_t ti = 0; ti < tasks.size(); ti++) {
		FuncTask &ft = tasks[ti];
		if (!lower_session_lower_body(&lower_sess, ft.func_idx) || !lower_errors.empty()) {
			if (lower_errors.empty()) {
				lower_errors.push_back("failed to lower procedure body to verification IR");
			}
			for (size_t ei = 0; ei < lower_errors.size(); ei++) {
				CheckResult r;
				r.status = CHECK_ERROR;
				r.obligation.kind = OB_ASSERT;
				r.obligation.label = "lowering";
				r.message = lower_errors[ei];
				diag_add(&report, r);
			}
			driver_impl::print_report(report);
			if (z3api.loaded) odin_verify::z3::unload_z3(&z3api);
			return 1;
		}
		lower_session_flush_ext(&lower_sess);
		Func &fn = prog.funcs[ft.func_idx];
		if (use_cache) {
			ft.cache_key = cache_key_for_func(prog, fn, z3_ver_key, rlimit);
			uint32_t cached_vcs = 0;
			if (cache_lookup(cache_dir, ft.cache_key, &cached_vcs)) {
				ft.from_cache = true;
				ft.cached_vcs = cached_vcs;
				ft.cache_key.clear();
				ft.cache_key.shrink_to_fit();
				fn.body.reset();
				continue;
			}
		}
		ft.weight = stmt_weight(fn.body);
		fn.body.reset();
		uncached.push_back(ti);
	}
#if defined(__linux__)
	malloc_trim(0);
#endif

	if (uncached.size() >= 2 && max_workers > 1) {
		std::sort(uncached.begin(), uncached.end(), [&](size_t a, size_t b) {
			return tasks[a].weight > tasks[b].weight;
		});
	}

	struct StreamPool {
		const odin_verify::z3::Api *z3api;
		Program *                   prog;
		LowerSession *              lower_sess;
		std::mutex *                lower_mutex;
		const SmtOptions *          smt_opts;
		std::vector<FuncTask> *     tasks;
		const std::vector<size_t> * queue;
		const std::string *         cache_dir;
		bool                        use_cache;
		bool                        keep_proved;
		std::atomic<size_t>         next;
		std::atomic<uint32_t>       dump_counter;
		std::atomic<size_t>         completed;
	};

	auto run_one_task = +[](StreamPool *pool, size_t task_idx) {
		FuncTask &ft = (*pool->tasks)[task_idx];
		Func &fn = pool->prog->funcs[ft.func_idx];
		{
			std::lock_guard<std::mutex> lk(*pool->lower_mutex);
			(void)lower_session_lower_body(pool->lower_sess, ft.func_idx);
		}
		std::vector<VC> local_vcs;
		generate_vcs(*pool->prog, fn, &local_vcs);
		fn.body.reset();
		std::vector<CheckResult> local_res;
		if (!local_vcs.empty()) {
			uint32_t dump_base = pool->dump_counter.fetch_add((uint32_t)local_vcs.size(), std::memory_order_relaxed);
			smt_check_func_vcs(*pool->z3api, *pool->prog, local_vcs, *pool->smt_opts, dump_base, &local_res);
		}
		local_vcs.clear();
		local_vcs.shrink_to_fit();
		bool all_proved = true;
		uint32_t total_vcs = (uint32_t)local_res.size();
		if (pool->keep_proved) {
			for (size_t j = 0; j < local_res.size(); j++) {
				if (local_res[j].status != CHECK_PROVED) {
					all_proved = false;
					break;
				}
			}
			ft.results = std::move(local_res);
		} else {
			for (size_t j = 0; j < local_res.size(); j++) {
				if (local_res[j].status == CHECK_PROVED) {
					ft.proved_vcs++;
					ft.proved_ms += local_res[j].elapsed_ms;
				} else {
					all_proved = false;
					ft.results.push_back(std::move(local_res[j]));
				}
			}
			local_res.clear();
			local_res.shrink_to_fit();
		}
		if (all_proved && pool->use_cache) {
			cache_store(*pool->cache_dir, ft.cache_key, total_vcs);
		}
		if (all_proved) {
			ft.cache_key.clear();
			ft.cache_key.shrink_to_fit();
		}
#if defined(__linux__)
		size_t done = pool->completed.fetch_add(1, std::memory_order_relaxed) + 1;
		if (total_vcs >= 8U || (done & 3U) == 0U) {
			malloc_trim(0);
		}
#endif
	};

	if (!uncached.empty()) {
		std::mutex lower_mutex;
		StreamPool pool;
		pool.z3api = &z3api;
		pool.prog = &prog;
		pool.lower_sess = &lower_sess;
		pool.lower_mutex = &lower_mutex;
		pool.smt_opts = &smt_opts;
		pool.tasks = &tasks;
		pool.queue = &uncached;
		pool.cache_dir = &cache_dir;
		pool.use_cache = use_cache;
		pool.keep_proved = keep_proved;
		pool.next.store(0, std::memory_order_relaxed);
		pool.dump_counter.store(0, std::memory_order_relaxed);
		pool.completed.store(0, std::memory_order_relaxed);

		if (uncached.size() >= 2 && max_workers > 1) {
			size_t num_workers = uncached.size() < max_workers ? uncached.size() : max_workers;
#if defined(_WIN32)
			struct WinCtx {
				StreamPool *pool;
				void (*fn)(StreamPool *, size_t);
			};
			WinCtx wctx = {&pool, run_one_task};
			auto win_worker = [](void *data) -> isize {
				WinCtx *w = (WinCtx *)data;
				StreamPool *p = w->pool;
				for (;;) {
					size_t k = p->next.fetch_add(1, std::memory_order_relaxed);
					if (k >= p->queue->size()) break;
					w->fn(p, (*p->queue)[k]);
				}
				return 0;
			};
			TaskGroup vg = {};
			for (size_t c_idx = 0; c_idx < num_workers; c_idx++) {
				thread_pool_add_task(&vg, win_worker, &wctx);
			}
			thread_pool_wait(&vg);
#else
			struct WorkerCtx {
				StreamPool *pool;
				void (*fn)(StreamPool *, size_t);
			};
			WorkerCtx wctx = {&pool, run_one_task};
			auto pthread_trampoline = [](void *data) -> void * {
				WorkerCtx *w = (WorkerCtx *)data;
				StreamPool *p = w->pool;
				for (;;) {
					size_t k = p->next.fetch_add(1, std::memory_order_relaxed);
					if (k >= p->queue->size()) break;
					w->fn(p, (*p->queue)[k]);
				}
				return nullptr;
			};
			pthread_attr_t attr;
			pthread_attr_init(&attr);
			pthread_attr_setstacksize(&attr, 16U * 1024U * 1024U);
			std::vector<pthread_t> threads(num_workers);
			std::vector<bool> started(num_workers, false);
			size_t any_started = 0;
			for (size_t c_idx = 0; c_idx < num_workers; c_idx++) {
				if (pthread_create(&threads[c_idx], &attr, pthread_trampoline, &wctx) == 0) {
					started[c_idx] = true;
					any_started++;
				}
			}
			pthread_attr_destroy(&attr);
			if (any_started == 0) {
				pthread_trampoline(&wctx);
			}
			for (size_t c_idx = 0; c_idx < num_workers; c_idx++) {
				if (started[c_idx]) {
					pthread_join(threads[c_idx], nullptr);
				}
			}
#endif
#if defined(__linux__)
			malloc_trim(0);
#endif
			for (size_t k = 0; k < uncached.size(); k++) {
				FuncTask &ft = tasks[uncached[k]];
				bool mem_contended = false;
				for (size_t j = 0; j < ft.results.size(); j++) {
					const CheckResult &r = ft.results[j];
					if (r.status == CHECK_UNKNOWN || r.status == CHECK_ERROR) {
						if (r.message.find("out of memory") != std::string::npos ||
						    r.message.find("canceled") != std::string::npos) {
							mem_contended = true;
							break;
						}
					}
				}
				if (mem_contended) {
					ft.proved_vcs = 0;
					ft.proved_ms = 0;
					ft.results.clear();
					run_one_task(&pool, uncached[k]);
				}
				ft.cache_key.clear();
				ft.cache_key.shrink_to_fit();
			}
		} else {
			for (size_t k = 0; k < uncached.size(); k++) {
				run_one_task(&pool, uncached[k]);
				tasks[uncached[k]].cache_key.clear();
				tasks[uncached[k]].cache_key.shrink_to_fit();
			}
		}
#if defined(__linux__)
		malloc_trim(0);
#endif
	}

	for (size_t i = 0; i < tasks.size(); i++) {
		FuncTask &ft = tasks[i];
		const Func &fn = prog.funcs[ft.func_idx];
		if (ft.from_cache) {
			if (keep_proved) {
				for (uint32_t k = 0; k < ft.cached_vcs; k++) {
					CheckResult cached;
					cached.status = CHECK_PROVED;
					cached.from_cache = true;
					cached.obligation.kind = OB_POST;
					cached.obligation.proc_name = ft.proc_name;
					cached.obligation.pos = fn.pos;
					cached.obligation.label = "cached";
					diag_add(&report, cached);
				}
			} else {
				diag_add_proved_summary(&report, ft.cached_vcs, ft.cached_vcs, 0);
			}
			continue;
		}
		if (!keep_proved && ft.proved_vcs > 0) {
			diag_add_proved_summary(&report, ft.proved_vcs, 0, ft.proved_ms);
		}
		for (size_t j = 0; j < ft.results.size(); j++) {
			diag_add(&report, ft.results[j]);
		}
	}

	driver_impl::print_report(report);

	if (z3api.loaded) {
		odin_verify::z3::unload_z3(&z3api);
	}

	return report.ok() ? 0 : 1;
}
