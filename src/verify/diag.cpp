#include "diag.hpp"

#include <stdio.h>
#include <string>

namespace odin_verify {
namespace vir {
namespace diag_impl {

static const char *status_json_name(CheckStatus s) {
	switch (s) {
	case CHECK_PROVED:  return "proved";
	case CHECK_REFUTED: return "refuted";
	case CHECK_UNKNOWN: return "unknown";
	case CHECK_ERROR:   return "error";
	}
	return "error";
}

static const char *status_text_heading(CheckStatus s) {
	switch (s) {
	case CHECK_PROVED:  return "Proved";
	case CHECK_REFUTED: return "Verification Error";
	case CHECK_UNKNOWN: return "Verification Unknown";
	case CHECK_ERROR:   return "Verification Internal Error";
	}
	return "Verification Internal Error";
}

static void print_json_string(FILE *fp, const std::string &s) {
	fputc('"', fp);
	for (size_t i = 0; i < s.size(); i++) {
		unsigned char c = (unsigned char)s[i];
		switch (c) {
		case '"':  fputs("\\\"", fp); break;
		case '\\': fputs("\\\\", fp); break;
		case '\b': fputs("\\b", fp); break;
		case '\f': fputs("\\f", fp); break;
		case '\n': fputs("\\n", fp); break;
		case '\r': fputs("\\r", fp); break;
		case '\t': fputs("\\t", fp); break;
		default:
			if (c < 0x20) {
				fprintf(fp, "\\u%04x", (unsigned)c);
			} else {
				fputc((int)c, fp);
			}
			break;
		}
	}
	fputc('"', fp);
}

} // namespace diag_impl

void diag_add(DiagReport *report, const CheckResult &res) {
	if (!report) {
		return;
	}
	if (report->keep_proved_results || res.status != CHECK_PROVED) {
		report->results.push_back(res);
	}
	report->total_ms += res.elapsed_ms;
	if (res.from_cache) {
		report->cached_count++;
	}
	switch (res.status) {
	case CHECK_PROVED:  report->proved_count++; break;
	case CHECK_REFUTED: report->refuted_count++; break;
	case CHECK_UNKNOWN: report->unknown_count++; break;
	case CHECK_ERROR:   report->error_count++; break;
	}
}

void diag_add_proved_summary(DiagReport *report, uint32_t proved, uint32_t cached, uint64_t elapsed_ms) {
	if (!report) {
		return;
	}
	report->proved_count += proved;
	report->cached_count += cached;
	report->total_ms += elapsed_ms;
}

void diag_print_text(const DiagReport &report) {
	for (size_t i = 0; i < report.results.size(); i++) {
		const CheckResult &r = report.results[i];
		if (r.status == CHECK_PROVED) {
			continue;
		}
		const Obligation &ob = r.obligation;
		const char *file = ob.pos.file.empty() ? "<unknown>" : ob.pos.file.c_str();
		const char *proc = ob.proc_name.empty() ? "<unknown>" : ob.proc_name.c_str();
		const char *kind = obligation_kind_name(ob.kind);
		fprintf(
			stderr,
			"%s(%d:%d) %s [%s] in %s: %s\n",
			file,
			ob.pos.line,
			ob.pos.col,
			diag_impl::status_text_heading(r.status),
			kind ? kind : "unknown",
			proc,
			ob.label.c_str()
		);
		if (!r.message.empty()) {
			fprintf(stderr, "    %s\n", r.message.c_str());
		}
		for (size_t j = 0; j < r.model.size(); j++) {
			fprintf(
				stderr,
				"    %s = %s\n",
				r.model[j].name.c_str(),
				r.model[j].formatted_value.c_str()
			);
		}
		if (!r.trace.empty()) {
			fprintf(stderr, "    trace:\n");
			for (size_t j = 0; j < r.trace.size(); j++) {
				fprintf(stderr, "      %s\n", r.trace[j].c_str());
			}
		}
	}

	const char *z3v = report.z3_version.empty() ? "unavailable" : report.z3_version.c_str();
	fprintf(
		stderr,
		"verify: %u proved (%u cached), %u failed, %u unknown, %u errors (%llu ms, Z3 %s)\n",
		report.proved_count,
		report.cached_count,
		report.refuted_count,
		report.unknown_count,
		report.error_count,
		(unsigned long long)report.total_ms,
		z3v
	);
	fflush(stderr);
}

void diag_print_json(const DiagReport &report) {
	fputs("{\"ok\":", stdout);
	fputs(report.ok() ? "true" : "false", stdout);
	fprintf(
		stdout,
		",\"proved\":%u,\"cached\":%u,\"failed\":%u,\"unknown\":%u,\"errors\":%u,\"total_ms\":%llu,\"z3_version\":",
		report.proved_count,
		report.cached_count,
		report.refuted_count,
		report.unknown_count,
		report.error_count,
		(unsigned long long)report.total_ms
	);
	diag_impl::print_json_string(stdout, report.z3_version);
	fputs(",\"results\":[", stdout);
	for (size_t i = 0; i < report.results.size(); i++) {
		if (i > 0) fputc(',', stdout);
		const CheckResult &r = report.results[i];
		const Obligation &ob = r.obligation;
		const char *kind = obligation_kind_name(ob.kind);

		fputs("{\"status\":", stdout);
		diag_impl::print_json_string(stdout, diag_impl::status_json_name(r.status));
		fputs(",\"kind\":", stdout);
		diag_impl::print_json_string(stdout, kind ? kind : "unknown");
		fputs(",\"proc\":", stdout);
		diag_impl::print_json_string(stdout, ob.proc_name);
		fputs(",\"label\":", stdout);
		diag_impl::print_json_string(stdout, ob.label);
		fputs(",\"file\":", stdout);
		diag_impl::print_json_string(stdout, ob.pos.file);
		fprintf(stdout, ",\"line\":%d,\"col\":%d,\"message\":", ob.pos.line, ob.pos.col);
		diag_impl::print_json_string(stdout, r.message);
		fprintf(
			stdout,
			",\"elapsed_ms\":%llu,\"states_explored\":%llu,\"from_cache\":%s,\"model\":[",
			(unsigned long long)r.elapsed_ms,
			(unsigned long long)r.states_explored,
			r.from_cache ? "true" : "false"
		);
		for (size_t j = 0; j < r.model.size(); j++) {
			if (j > 0) fputc(',', stdout);
			fputs("{\"name\":", stdout);
			diag_impl::print_json_string(stdout, r.model[j].name);
			fputs(",\"value\":", stdout);
			diag_impl::print_json_string(stdout, r.model[j].formatted_value);
			fputs(",\"type\":", stdout);
			diag_impl::print_json_string(stdout, type_to_string(r.model[j].type));
			fputc('}', stdout);
		}
		fputs("],\"trace\":[", stdout);
		for (size_t j = 0; j < r.trace.size(); j++) {
			if (j > 0) fputc(',', stdout);
			diag_impl::print_json_string(stdout, r.trace[j]);
		}
		fputs("]}", stdout);
	}
	fputs("]}\n", stdout);
	fflush(stdout);
}

} // namespace vir
} // namespace odin_verify
