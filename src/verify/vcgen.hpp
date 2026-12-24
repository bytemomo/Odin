#ifndef ODIN_VERIFY_VCGEN_HPP
#define ODIN_VERIFY_VCGEN_HPP

#include "vir.hpp"
#include <vector>

namespace odin_verify {
namespace vir {

void generate_vcs(
	const Program &prog,
	const Func &fn,
	std::vector<VC> *out
);

} // namespace vir
} // namespace odin_verify

#endif
