#ifndef ODIN_VERIFY_SMT_Z3_HPP
#define ODIN_VERIFY_SMT_Z3_HPP

#include "vir.hpp"
#include "z3_dyn.hpp"
#include <string>
#include <vector>

namespace odin_verify {
namespace vir {

struct SmtOptions {
	uint32_t    timeout_ms;
	uint32_t    rlimit;
	std::string dump_smt_dir;
	SmtOptions() : timeout_ms(60000), rlimit(60000000) {}
};

void smt_check_func_vcs(
	const z3::Api &z3api,
	const Program &prog,
	const std::vector<VC> &vcs,
	const SmtOptions &opts,
	uint32_t dump_base_index,
	std::vector<CheckResult> *out
);

CheckResult smt_check_vc(
	const z3::Api &z3api,
	const Program &prog,
	const VC &vc,
	const SmtOptions &opts,
	uint32_t dump_index = 0
);

} // namespace vir
} // namespace odin_verify

#endif
