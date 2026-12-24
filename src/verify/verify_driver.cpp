#include "verify_api.hpp"
#include "vir.hpp"
#include "cache.hpp"
#include "diag.hpp"
#include "lower.hpp"
#include "vcgen.hpp"
#include "smt_z3.hpp"
#include "model_check.hpp"
#include "z3_dyn.hpp"

#include <errno.h>
#include <stdint.h>
#include <stdio.h>
#include <string>
#include <vector>

#if defined(_WIN32)
#include <direct.h>
#include <sys/stat.h>
#else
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

	for (size_t i = 0; i < prog.funcs.size(); i++) {
		const Func &fn = prog.funcs[i];
		if (fn.kind == FN_SPEC || fn.is_trusted) {
			continue;
		}

		std::string proc_name = fn.qualified_name.empty() ? fn.name : fn.qualified_name;
		std::string cache_key;
		if (use_cache) {
			cache_key = cache_key_for_func(prog, fn, z3_ver_key, flags_digest);
			uint32_t cached_vcs = 0;
			if (cache_lookup(cache_dir, cache_key, &cached_vcs)) {
				for (uint32_t k = 0; k < cached_vcs; k++) {
					CheckResult cached;
					cached.status = CHECK_PROVED;
					cached.from_cache = true;
					cached.obligation.kind = (fn.kind == FN_MODEL) ? OB_MODEL_CHECK : OB_POST;
					cached.obligation.proc_name = proc_name;
					cached.obligation.pos = fn.pos;
					cached.obligation.label = "cached";
					diag_add(&report, cached);
				}
				continue;
			}
		}

		std::vector<CheckResult> fn_results;
		if (fn.kind == FN_MODEL) {
			if (fn.model_cfg.is_bmc) {
				fn_results = mc_run_bmc(z3api, prog, fn, smt_opts);
			} else {
				fn_results = mc_run_explicit(prog, fn);
			}
		} else {
			std::vector<VC> vcs;
			generate_vcs(prog, fn, &vcs);
			for (size_t j = 0; j < vcs.size(); j++) {
				fn_results.push_back(smt_check_vc(z3api, prog, vcs[j], smt_opts, dump_index++));
			}
		}

		bool all_proved = true;
		for (size_t j = 0; j < fn_results.size(); j++) {
			if (fn_results[j].status != CHECK_PROVED) {
				all_proved = false;
			}
			diag_add(&report, fn_results[j]);
		}

		if (all_proved && use_cache) {
			cache_store(cache_dir, cache_key, (uint32_t)fn_results.size());
		}
	}

	driver_impl::print_report(report);

	if (z3api.loaded) {
		odin_verify::z3::unload_z3(&z3api);
	}

	return report.ok() ? 0 : 1;
}
