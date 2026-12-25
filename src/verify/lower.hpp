#ifndef ODIN_VERIFY_LOWER_HPP
#define ODIN_VERIFY_LOWER_HPP

#include "vir.hpp"
#include "verify_api.hpp"

namespace odin_verify {
namespace vir {

struct LowerSession {
	void *impl;
	LowerSession() : impl(nullptr) {}
	~LowerSession();
};

bool lower_session_begin(LowerSession *sess, Checker *c, VerifyState *vs, Program *out, std::vector<std::string> *errors);
bool lower_session_lower_body(LowerSession *sess, size_t func_idx);
void lower_session_flush_ext(LowerSession *sess);
bool lower_program(Checker *c, VerifyState *vs, Program *out, std::vector<std::string> *errors);

} // namespace vir
} // namespace odin_verify

#endif
