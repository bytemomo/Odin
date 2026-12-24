#ifndef ODIN_VERIFY_MODEL_CHECK_HPP
#define ODIN_VERIFY_MODEL_CHECK_HPP

#include "vir.hpp"
#include "smt_z3.hpp"
#include "z3_dyn.hpp"
#include <vector>

namespace odin_verify {
namespace vir {

std::vector<CheckResult> mc_run_explicit(
	const Program &prog,
	const Func &fn
);

std::vector<CheckResult> mc_run_bmc(
	const z3::Api &z3api,
	const Program &prog,
	const Func &fn,
	const SmtOptions &opts
);

} // namespace vir
} // namespace odin_verify

#endif
