#ifndef ODIN_VERIFY_CACHE_HPP
#define ODIN_VERIFY_CACHE_HPP

#include "vir.hpp"
#include <string>

namespace odin_verify {
namespace vir {

std::string sha256_hex(const std::string &data);

std::string cache_key_for_func(
	const Program &prog,
	const Func &fn,
	const std::string &z3_version,
	const std::string &flags_digest
);

bool cache_lookup(const std::string &cache_dir, const std::string &key, uint32_t *vc_count_out = nullptr);
bool cache_store(const std::string &cache_dir, const std::string &key, uint32_t vc_count);

} // namespace vir
} // namespace odin_verify

#endif
