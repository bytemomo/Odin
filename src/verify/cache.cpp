#include "cache.hpp"

#include <atomic>
#include <errno.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <string.h>
#include <string>

#if defined(_WIN32)
#include <direct.h>
#include <process.h>
#include <sys/stat.h>
#else
#include <sys/stat.h>
#include <sys/types.h>
#include <unistd.h>
#endif

namespace odin_verify {
namespace vir {
namespace cache_impl {

static const uint32_t SHA256_K[64] = {
	0x428a2f98U, 0x71374491U, 0xb5c0fbcfU, 0xe9b5dba5U, 0x3956c25bU, 0x59f111f1U, 0x923f82a4U, 0xab1c5ed5U,
	0xd807aa98U, 0x12835b01U, 0x243185beU, 0x550c7dc3U, 0x72be5d74U, 0x80deb1feU, 0x9bdc06a7U, 0xc19bf174U,
	0xe49b69c1U, 0xefbe4786U, 0x0fc19dc6U, 0x240ca1ccU, 0x2de92c6fU, 0x4a7484aaU, 0x5cb0a9dcU, 0x76f988daU,
	0x983e5152U, 0xa831c66dU, 0xb00327c8U, 0xbf597fc7U, 0xc6e00bf3U, 0xd5a79147U, 0x06ca6351U, 0x14292967U,
	0x27b70a85U, 0x2e1b2138U, 0x4d2c6dfcU, 0x53380d13U, 0x650a7354U, 0x766a0abbU, 0x81c2c92eU, 0x92722c85U,
	0xa2bfe8a1U, 0xa81a664bU, 0xc24b8b70U, 0xc76c51a3U, 0xd192e819U, 0xd6990624U, 0xf40e3585U, 0x106aa070U,
	0x19a4c116U, 0x1e376c08U, 0x2748774cU, 0x34b0bcb5U, 0x391c0cb3U, 0x4ed8aa4aU, 0x5b9cca4fU, 0x682e6ff3U,
	0x748f82eeU, 0x78a5636fU, 0x84c87814U, 0x8cc70208U, 0x90befffaU, 0xa4506cebU, 0xbef9a3f7U, 0xc67178f2U
};

static inline uint32_t rotr32(uint32_t x, uint32_t n) {
	return (x >> n) | (x << (32U - n));
}

struct Sha256Ctx {
	uint32_t state[8];
	uint64_t bitlen;
	uint8_t  block[64];
	size_t   block_len;

	void init() {
		state[0] = 0x6a09e667U;
		state[1] = 0xbb67ae85U;
		state[2] = 0x3c6ef372U;
		state[3] = 0xa54ff53aU;
		state[4] = 0x510e527fU;
		state[5] = 0x9b05688cU;
		state[6] = 0x1f83d9abU;
		state[7] = 0x5be0cd19U;
		bitlen = 0;
		block_len = 0;
	}

	void transform(const uint8_t chunk[64]) {
		uint32_t w[64];
		for (int i = 0; i < 16; i++) {
			w[i] = ((uint32_t)chunk[i * 4 + 0] << 24) |
			       ((uint32_t)chunk[i * 4 + 1] << 16) |
			       ((uint32_t)chunk[i * 4 + 2] << 8)  |
			       ((uint32_t)chunk[i * 4 + 3]);
		}
		for (int i = 16; i < 64; i++) {
			uint32_t s0 = rotr32(w[i - 15], 7) ^ rotr32(w[i - 15], 18) ^ (w[i - 15] >> 3);
			uint32_t s1 = rotr32(w[i - 2], 17) ^ rotr32(w[i - 2], 19) ^ (w[i - 2] >> 10);
			w[i] = w[i - 16] + s0 + w[i - 7] + s1;
		}

		uint32_t a = state[0];
		uint32_t b = state[1];
		uint32_t c = state[2];
		uint32_t d = state[3];
		uint32_t e = state[4];
		uint32_t f = state[5];
		uint32_t g = state[6];
		uint32_t h = state[7];

		for (int i = 0; i < 64; i++) {
			uint32_t S1 = rotr32(e, 6) ^ rotr32(e, 11) ^ rotr32(e, 25);
			uint32_t ch = (e & f) ^ ((~e) & g);
			uint32_t temp1 = h + S1 + ch + SHA256_K[i] + w[i];
			uint32_t S0 = rotr32(a, 2) ^ rotr32(a, 13) ^ rotr32(a, 22);
			uint32_t maj = (a & b) ^ (a & c) ^ (b & c);
			uint32_t temp2 = S0 + maj;

			h = g;
			g = f;
			f = e;
			e = d + temp1;
			d = c;
			c = b;
			b = a;
			a = temp1 + temp2;
		}

		state[0] += a;
		state[1] += b;
		state[2] += c;
		state[3] += d;
		state[4] += e;
		state[5] += f;
		state[6] += g;
		state[7] += h;
	}

	void update(const uint8_t *data, size_t len) {
		for (size_t i = 0; i < len; i++) {
			block[block_len++] = data[i];
			if (block_len == 64) {
				transform(block);
				bitlen += 512ULL;
				block_len = 0;
			}
		}
	}

	void final(uint8_t digest[32]) {
		uint64_t total_bits = bitlen + (uint64_t)block_len * 8ULL;
		block[block_len++] = 0x80;
		if (block_len > 56) {
			while (block_len < 64) {
				block[block_len++] = 0x00;
			}
			transform(block);
			block_len = 0;
		}
		while (block_len < 56) {
			block[block_len++] = 0x00;
		}
		for (int i = 7; i >= 0; i--) {
			block[56 + (7 - i)] = (uint8_t)((total_bits >> (i * 8)) & 0xffULL);
		}
		transform(block);

		for (int i = 0; i < 8; i++) {
			digest[i * 4 + 0] = (uint8_t)((state[i] >> 24) & 0xffU);
			digest[i * 4 + 1] = (uint8_t)((state[i] >> 16) & 0xffU);
			digest[i * 4 + 2] = (uint8_t)((state[i] >> 8)  & 0xffU);
			digest[i * 4 + 3] = (uint8_t)(state[i] & 0xffU);
		}
	}
};

static bool make_single_dir(const std::string &path) {
	if (path.empty()) return true;
#if defined(_WIN32)
	if (_mkdir(path.c_str()) == 0) return true;
	if (errno == EEXIST) {
		struct _stat st;
		if (_stat(path.c_str(), &st) == 0 && (st.st_mode & _S_IFDIR) != 0) {
			return true;
		}
	}
	return false;
#else
	if (mkdir(path.c_str(), 0755) == 0) return true;
	if (errno == EEXIST) {
		struct stat st;
		if (stat(path.c_str(), &st) == 0 && S_ISDIR(st.st_mode)) {
			return true;
		}
	}
	return false;
#endif
}

static bool mkdir_recursive(const std::string &dir) {
	if (dir.empty()) return false;
	std::string cur;
	cur.reserve(dir.size());

	size_t i = 0;
	if (dir[0] == '/' || dir[0] == '\\') {
		cur.push_back(dir[0]);
		i = 1;
	}
#if defined(_WIN32)
	if (dir.size() >= 2 && dir[1] == ':') {
		cur.append(dir.substr(0, 2));
		i = 2;
		if (i < dir.size() && (dir[i] == '/' || dir[i] == '\\')) {
			cur.push_back(dir[i]);
			i++;
		}
	}
#endif

	for (; i < dir.size(); i++) {
		char c = dir[i];
		if (c == '/' || c == '\\') {
			if (!cur.empty() && !make_single_dir(cur)) {
				return false;
			}
			cur.push_back(c);
		} else {
			cur.push_back(c);
		}
	}
	return make_single_dir(cur);
}

static std::string join_path(const std::string &dir, const std::string &file) {
	if (dir.empty()) return file;
	char last = dir[dir.size() - 1];
	if (last == '/' || last == '\\') {
		return dir + file;
	}
	return dir + "/" + file;
}

static bool is_valid_key(const std::string &key) {
	if (key.empty()) return false;
	for (size_t i = 0; i < key.size(); i++) {
		char c = key[i];
		bool ok = (c >= '0' && c <= '9') || (c >= 'a' && c <= 'f') ||
		          (c >= 'A' && c <= 'F') || c == '_' || c == '-';
		if (!ok) return false;
	}
	return true;
}

static std::atomic<uint64_t> g_tmp_seq(0);

static void append_field(std::string *out, const std::string &s) {
	char buf[32];
	snprintf(buf, sizeof(buf), "%llu:", (unsigned long long)s.size());
	out->append(buf);
	out->append(s);
	out->push_back('|');
}

} // namespace cache_impl

std::string sha256_hex(const std::string &data) {
	cache_impl::Sha256Ctx ctx;
	ctx.init();
	if (!data.empty()) {
		ctx.update((const uint8_t *)data.data(), data.size());
	}
	uint8_t digest[32];
	ctx.final(digest);

	static const char HEX[17] = "0123456789abcdef";
	std::string out;
	out.resize(64);
	for (int i = 0; i < 32; i++) {
		out[i * 2 + 0] = HEX[(digest[i] >> 4) & 0x0f];
		out[i * 2 + 1] = HEX[digest[i] & 0x0f];
	}
	return out;
}

std::string cache_key_for_func(
	const Program &prog,
	const Func &fn,
	const std::string &z3_version,
	uint32_t rlimit
) {
	char opts_buf[64];
	snprintf(opts_buf, sizeof(opts_buf), "rlimit=%u;strict=%d", rlimit, fn.is_strict ? 1 : 0);
	std::string buf;
	buf.reserve(256);
	cache_impl::append_field(&buf, "odin-verify-v2");
	cache_impl::append_field(&buf, z3_version);
	cache_impl::append_field(&buf, std::string(opts_buf));
	cache_impl::append_field(&buf, hash_func_contract(fn));
	cache_impl::append_field(&buf, hash_func_body(prog, fn));
	return sha256_hex(buf);
}

bool cache_lookup(const std::string &cache_dir, const std::string &key, uint32_t *vc_count_out) {
	if (cache_dir.empty() || !cache_impl::is_valid_key(key)) {
		return false;
	}
	std::string path = cache_impl::join_path(cache_dir, key + ".ok");
	FILE *fp = fopen(path.c_str(), "rb");
	if (!fp) {
		return false;
	}
	char hdr[64];
	size_t n = fread(hdr, 1, sizeof(hdr) - 1, fp);
	fclose(fp);
	hdr[n] = '\0';
	if (strncmp(hdr, "odin-verify-v2\n", 15) != 0) {
		return false;
	}
	if (vc_count_out != nullptr) {
		unsigned int cnt = 1;
		if (sscanf(hdr + 15, "vc_count=%u", &cnt) == 1) {
			*vc_count_out = (uint32_t)cnt;
		} else {
			*vc_count_out = 1;
		}
	}
	return true;
}

bool cache_store(const std::string &cache_dir, const std::string &key, uint32_t vc_count) {
	if (cache_dir.empty() || !cache_impl::is_valid_key(key)) {
		return false;
	}
	if (!cache_impl::mkdir_recursive(cache_dir)) {
		return false;
	}

	uint64_t seq = cache_impl::g_tmp_seq.fetch_add(1, std::memory_order_relaxed);
#if defined(_WIN32)
	unsigned long pid = (unsigned long)_getpid();
#else
	unsigned long pid = (unsigned long)getpid();
#endif

	char tmp_name[128];
	snprintf(tmp_name, sizeof(tmp_name), ".tmp.%lu.%llu.%s", pid, (unsigned long long)seq, key.c_str());
	std::string tmp_path = cache_impl::join_path(cache_dir, tmp_name);
	std::string final_path = cache_impl::join_path(cache_dir, key + ".ok");

	FILE *fp = fopen(tmp_path.c_str(), "wb");
	if (!fp) {
		return false;
	}
	char payload[64];
	int plen = snprintf(payload, sizeof(payload), "odin-verify-v2\nvc_count=%u\n", vc_count);
	bool write_ok = (plen > 0) && (fwrite(payload, 1, (size_t)plen, fp) == (size_t)plen);
	if (fflush(fp) != 0) {
		write_ok = false;
	}
	if (fclose(fp) != 0) {
		write_ok = false;
	}
	if (!write_ok) {
		remove(tmp_path.c_str());
		return false;
	}

#if defined(_WIN32)
	remove(final_path.c_str());
#endif
	if (rename(tmp_path.c_str(), final_path.c_str()) != 0) {
		remove(tmp_path.c_str());
		return false;
	}
	return true;
}

} // namespace vir
} // namespace odin_verify
