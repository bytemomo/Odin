#ifndef ODIN_VERIFY_DIAG_HPP
#define ODIN_VERIFY_DIAG_HPP

#include "vir.hpp"
#include <string>
#include <vector>

namespace odin_verify {
namespace vir {

struct DiagReport {
	std::vector<CheckResult> results;
	uint32_t proved_count;
	uint32_t cached_count;
	uint32_t refuted_count;
	uint32_t unknown_count;
	uint32_t error_count;
	uint64_t total_ms;
	std::string z3_version;
	bool keep_proved_results;

	DiagReport()
		: proved_count(0), cached_count(0), refuted_count(0),
		  unknown_count(0), error_count(0), total_ms(0), keep_proved_results(true) {}

	bool ok() const {
		return refuted_count == 0 && unknown_count == 0 && error_count == 0;
	}
};

void diag_add(DiagReport *report, const CheckResult &res);
void diag_add_proved_summary(DiagReport *report, uint32_t proved, uint32_t cached, uint64_t elapsed_ms);
void diag_print_text(const DiagReport &report);
void diag_print_json(const DiagReport &report);

} // namespace vir
} // namespace odin_verify

#endif
