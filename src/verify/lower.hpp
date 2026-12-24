#ifndef ODIN_VERIFY_LOWER_HPP
#define ODIN_VERIFY_LOWER_HPP

#include "vir.hpp"
#include "verify_api.hpp"

namespace odin_verify {
namespace vir {

bool lower_program(Checker *c, VerifyState *vs, Program *out, std::vector<std::string> *errors);

} // namespace vir
} // namespace odin_verify

#endif
