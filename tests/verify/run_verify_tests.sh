#!/usr/bin/env bash
set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ODIN_ROOT="$(cd "$SCRIPT_DIR/../.." && pwd)"
ODIN_BIN="${ODIN_BIN:-$ODIN_ROOT/odin}"
Z3_LIB="${ODIN_Z3_LIB:-/workspaces/smelter/build/stage/smelter-0.1.0-linux-x86_64-portable/share/smelter/runtime/lib/libz3.so.4.16}"

TMP_DIR="$(mktemp -d)"
trap 'rm -rf "$TMP_DIR"' EXIT

pass() { echo "[PASS] $1"; }
fail() { echo "[FAIL] $1"; exit 1; }

echo "Using ODIN_BIN=$ODIN_BIN"
echo "Using Z3_LIB=$Z3_LIB"

# 1. Positive proofs: basic_pass
out="$("$ODIN_BIN" verify "$SCRIPT_DIR/basic_pass" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "basic_pass failed: $out"
pass "basic_pass verify"

# 2. Zero-cost erasure build + run for basic_pass
"$ODIN_BIN" build "$SCRIPT_DIR/basic_pass" -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/basic_pass_bin" >/dev/null
"$TMP_DIR/basic_pass_bin"
pass "basic_pass erasure build & run"

# 3. Positive proofs: advanced_pass (u128, clz, #mut/#old, @(ghost), @(trusted), Sorted_Intervals binary search)
out="$("$ODIN_BIN" verify "$SCRIPT_DIR/advanced_pass" -verify-z3="$Z3_LIB" -verify-no-cache -verify-timeout=5000 2>&1)"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "advanced_pass failed: $out"
"$ODIN_BIN" build "$SCRIPT_DIR/advanced_pass" -verify -verify-z3="$Z3_LIB" -verify-no-cache -verify-timeout=5000 -out:"$TMP_DIR/advanced_pass_bin" >/dev/null
"$TMP_DIR/advanced_pass_bin"
pass "advanced_pass verify + erasure build & run"

# 4. Negative counterexample tests (text)
if out="$("$ODIN_BIN" verify "$SCRIPT_DIR/neg_bugs" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "neg_bugs unexpectedly passed"
fi
echo "$out" | grep -q "\[overflow\]" || fail "neg_bugs missing [overflow]"
echo "$out" | grep -q "\[div-by-zero\]" || fail "neg_bugs missing [div-by-zero]"
echo "$out" | grep -q "\[shift-bounds\]" || fail "neg_bugs missing [shift-bounds]"
echo "$out" | grep -q "\[postcondition\]" || fail "neg_bugs missing [postcondition]"
echo "$out" | grep -q "\[struct-invariant\]" || fail "neg_bugs missing [struct-invariant]"
echo "$out" | grep -q "\[slice-bounds\]" || fail "neg_bugs missing [slice-bounds]"
pass "neg_bugs text counterexamples"

# 5. Negative counterexample tests (JSON)
json_out="$("$ODIN_BIN" verify "$SCRIPT_DIR/neg_bugs" -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert d["failed"] == 6, d
kinds = {r["kind"] for r in d["results"] if r["status"] == "refuted"}
expected = {"overflow", "div-by-zero", "shift-bounds", "postcondition", "struct-invariant", "slice-bounds"}
assert kinds == expected, (kinds, expected)
for r in d["results"]:
    if r["status"] == "refuted":
        assert len(r["model"]) > 0, r
' "$json_out" || fail "neg_bugs JSON validation failed: $json_out"
pass "neg_bugs JSON schema & concrete models"

# 6. Phase A: @(ghost) / @(pure) proc forms, erasure, non-interference, modular vs -verify-transitive, -verify-tree, rlimit cache
cat > "$TMP_DIR/ghost_forms.odin" << 'EOF'
#+verify
package ghost_forms

@(ghost, pure)
is_pos :: proc(x: u64) -> bool {
	return x > 0
}

@(pure)
add_one :: proc(x: u64) -> (r: u64) where
	#pre  x < max(u64),
	#post r == x + 1
{
	return x + 1
}

@(ghost)
lemma_pos :: proc(x: u64) where
	#pre  x < max(u64),
	#post is_pos(add_one(x))
{}

@(private="file", ghost)
clause_ghost_lemma :: proc(x: u64) where
	#post (x ~ x) == 0
{}

@(ghost)
@(pure)
inline_ghost_spec :: proc(a, b: u64) -> bool {
	return a <= b
}

@(ghost)
inline_ghost_lemma :: proc(x: u64) where
	#pre  x < max(u64),
	#post inline_ghost_spec(x, x + 1)
{}

main :: proc() {
	if add_one(41) != 42 do panic("bad")
}
EOF
gf_out="$("$ODIN_BIN" verify "$TMP_DIR/ghost_forms.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "ghost_forms verify failed: $gf_out"
echo "$gf_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "ghost_forms bad summary: $gf_out"
"$ODIN_BIN" build "$TMP_DIR/ghost_forms.odin" -file -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/ghost_forms_bin" >/dev/null
"$TMP_DIR/ghost_forms_bin"

cat > "$TMP_DIR/reject_ghost_proc_call.odin" << 'EOF'
#+verify
package reject_ghost_proc_call
@(ghost)
helper_lemma :: proc(x: u64) where #post (x ~ x) == 0 {}
main :: proc() {
	helper_lemma(1)
}
EOF
if gp_out="$("$ODIN_BIN" verify "$TMP_DIR/reject_ghost_proc_call.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "ghost proc call in runtime code unexpectedly succeeded: $gp_out"
fi
echo "$gp_out" | grep -q "Ghost procedure" || fail "ghost proc call wrong error: $gp_out"

mkdir -p "$TMP_DIR/mod_tree/dep" "$TMP_DIR/mod_tree/app"
cat > "$TMP_DIR/mod_tree/dep/dep.odin" << 'EOF'
#+verify
package dep
dep_bad :: proc(x: u64) -> u64 where #post false {
	return x
}
@(pure)
dep_ok :: proc(x: u64) -> (r: u64) where
	#pre  x < max(u64),
	#post r == x + 1
{
	return x + 1
}
EOF
cat > "$TMP_DIR/mod_tree/app/app.odin" << 'EOF'
#+verify
package app
import "../dep"
use_dep :: proc(x: u64) -> (r: u64) where
	#pre  x < max(u64),
	#post r == x + 1
{
	return dep.dep_ok(x)
}
EOF
mod_out="$("$ODIN_BIN" verify "$TMP_DIR/mod_tree/app" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "modular verify unexpectedly failed on imported dep_bad: $mod_out"
echo "$mod_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "modular verify bad summary: $mod_out"
if tr_out="$("$ODIN_BIN" verify "$TMP_DIR/mod_tree/app" -verify-transitive -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "-verify-transitive unexpectedly passed despite dep_bad: $tr_out"
fi
echo "$tr_out" | grep -q "dep_bad" || fail "-verify-transitive missing dep_bad failure: $tr_out"
if tree_out="$("$ODIN_BIN" verify -verify-tree "$TMP_DIR/mod_tree" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "-verify-tree unexpectedly passed despite dep_bad: $tree_out"
fi
echo "$tree_out" | grep -q "dep_bad" || fail "-verify-tree missing dep_bad failure: $tree_out"
sed -i 's/#post false/#post true/' "$TMP_DIR/mod_tree/dep/dep.odin"
tree_ok="$("$ODIN_BIN" verify -verify-tree "$TMP_DIR/mod_tree" -verify-z3="$Z3_LIB" -verify-no-cache -verify-threads=2 -verify-rlimit=2000000 -verify-mem-mb=256 2>&1)" || fail "-verify-tree pass failed: $tree_ok"
echo "$tree_ok" | grep -q "0 failed, 0 unknown, 0 errors" || fail "-verify-tree pass bad summary: $tree_ok"
pass "phaseA (@(ghost)/@(pure) proc forms, erasure, non-interference, modular default, -verify-transitive, -verify-tree)"

# 7. Cache hit & contract-keyed invalidation tests
CACHE_DIR="$TMP_DIR/vcache"
CACHE_PKG="$TMP_DIR/cache_pkg"
cp -r "$SCRIPT_DIR/cache_test" "$CACHE_PKG"

# 7a. Cold run
c1="$("$ODIN_BIN" verify "$CACHE_PKG" -verify-z3="$Z3_LIB" -verify-cache="$CACHE_DIR" -verify-format=json 2>&1)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True and d["cached"] == 0 and d["proved"] > 0, d
' "$c1" || fail "cache cold run failed: $c1"

# 7b. Warm run (all cached with exact obligation count preserved)
c2="$("$ODIN_BIN" verify "$CACHE_PKG" -verify-z3="$Z3_LIB" -verify-cache="$CACHE_DIR" -verify-format=json 2>&1)"
python3 -c '
import json, sys
d1 = json.loads(sys.argv[1])
d2 = json.loads(sys.argv[2])
assert d2["ok"] is True and d2["cached"] == d2["proved"] and d2["proved"] == d1["proved"], (d1, d2)
' "$c1" "$c2" || fail "cache warm run failed: $c2"

# 7c. Change callee body ONLY (contract unchanged): caller MUST remain cached, helper MUST re-verify
sed -i 's/return x + 1/return x + 2/' "$CACHE_PKG/main.odin"
c3="$("$ODIN_BIN" verify "$CACHE_PKG" -verify-z3="$Z3_LIB" -verify-cache="$CACHE_DIR" -verify-format=json 2>&1)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
caller_res = [r for r in d["results"] if "caller" in r["proc"]]
helper_res = [r for r in d["results"] if "helper" in r["proc"]]
assert caller_res and all(r["from_cache"] for r in caller_res), caller_res
assert helper_res and all(not r["from_cache"] for r in helper_res), helper_res
' "$c3" || fail "cache body-only edit test failed: $c3"

# 7d. Change callee CONTRACT: BOTH helper and caller MUST re-verify (not cached)
sed -i 's/r <= x + 10/r <= x + 9/' "$CACHE_PKG/main.odin"
c4="$("$ODIN_BIN" verify "$CACHE_PKG" -verify-z3="$Z3_LIB" -verify-cache="$CACHE_DIR" -verify-format=json 2>&1)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True, d
caller_res = [r for r in d["results"] if "caller" in r["proc"]]
helper_res = [r for r in d["results"] if "helper" in r["proc"]]
assert caller_res and all(not r["from_cache"] for r in caller_res), caller_res
assert helper_res and all(not r["from_cache"] for r in helper_res), helper_res
' "$c4" || fail "cache contract-change invalidation test failed: $c4"
# 7e. Change rlimit: cache MUST miss (deterministic rlimit keying)
c5="$("$ODIN_BIN" verify "$CACHE_PKG" -verify-z3="$Z3_LIB" -verify-cache="$CACHE_DIR" -verify-rlimit=1234567 -verify-format=json 2>&1)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is True and d["cached"] == 0 and d["proved"] > 0, d
' "$c5" || fail "cache rlimit-change invalidation test failed: $c5"
pass "cache hit & contract/rlimit-keyed invalidation"

# 8. Non-#+verify backward compatibility
"$ODIN_BIN" run "$SCRIPT_DIR/non_verify_compat"
pass "non_verify_compat (spec/proof/model/it as ordinary identifiers)"

# 9. Soundness positive suite (unions, type switch, %%, loop break+decreases, it[i+1], #grows, MC mut/pre, BMC calls)
out="$("$ODIN_BIN" verify "$SCRIPT_DIR/soundness_pass" -verify-z3="$Z3_LIB" -verify-no-cache -verify-timeout=5000 2>&1)"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "soundness_pass failed: $out"
"$ODIN_BIN" build "$SCRIPT_DIR/soundness_pass" -verify -verify-z3="$Z3_LIB" -verify-no-cache -verify-timeout=5000 -out:"$TMP_DIR/soundness_pass_bin" >/dev/null
"$TMP_DIR/soundness_pass_bin"
pass "soundness_pass verify + erasure build & run"

# 10. Soundness negative suite (#grows, aliasing, index-aliasing, enum-validity, union-tag, signed-rem overflow, mut refined, #oom)
sn_json="$("$ODIN_BIN" verify "$SCRIPT_DIR/soundness_neg" -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
kinds = {r["kind"] for r in d["results"] if r["status"] == "refuted"}
expected = {"postcondition", "aliasing", "enum-validity", "union-tag", "overflow", "type-refinement", "assert"}
assert expected.issubset(kinds), (kinds, expected)
idx_alias = [r for r in d["results"] if r["status"] == "refuted" and r["kind"] == "aliasing" and "bad_index_alias" in r["proc"]]
assert idx_alias, d["results"]
for pname in ["bad_nested_index_alias", "bad_nested_field_alias", "bad_2d_index_alias", "bad_local_ptr_alias"]:
    hits = [r for r in d["results"] if r["status"] == "refuted" and r["kind"] == "aliasing" and pname in r["proc"]]
    assert hits, (pname, d["results"])
havoc_hits = [r for r in d["results"] if r["status"] == "refuted" and r["kind"] == "postcondition" and "bad_nested_havoc" in r["proc"]]
assert havoc_hits, d["results"]
' "$sn_json" || fail "soundness_neg validation failed: $sn_json"
pass "soundness_neg (#grows, aliasing, index-aliasing, enum, union, rem-ovf, mut-refinement, #oom)"

# 11. Compile-time @(ghost) non-interference and @(pure) body enforcement
cat > "$TMP_DIR/reject_ghost.odin" << 'EOF'
#+verify
package reject_ghost
main :: proc() {
	@(ghost) g := 1
	x := g + 1
	_ = x
}
EOF
if g_out="$("$ODIN_BIN" verify "$TMP_DIR/reject_ghost.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "ghost leak unexpectedly succeeded: $g_out"
fi
echo "$g_out" | grep -q "Ghost variable" || fail "ghost leak wrong error: $g_out"

cat > "$TMP_DIR/reject_pure.odin" << 'EOF'
#+verify
package reject_pure
impure :: proc(p: ^u64) where #mut p { p^ = 1 }
@(pure)
fake_pure :: proc(p: ^u64) -> u64 { impure(p); return p^ }
EOF
if p_out="$("$ODIN_BIN" verify "$TMP_DIR/reject_pure.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "impure call in @(pure) unexpectedly succeeded: $p_out"
fi
echo "$p_out" | grep -q "Impure procedure" || fail "impure @(pure) wrong error: $p_out"
pass "compile-time @(ghost) non-interference & @(pure) enforcement"

# 12. Spread append, string append, iterator for-in, and by-ref for-& verification (positive + negative)
cat > "$TMP_DIR/spread_and_ref_pass.odin" << 'EOF'
#+verify
package spread_and_ref_pass

spread_grows :: proc(s: ^[dynamic]u64, xs: []u64) where
	#mut   s,
	#grows s,
	#post  len(s^) == #old(len(s^)) + len(xs)
{
	_, _ = append(s, ..xs)
}

str_append_ok :: proc(s: ^[dynamic]u8) where
	#mut   s,
	#grows s,
	#post  len(s^) == #old(len(s^)) + 5
{
	_, _ = append(s, "hello")
}

bump_all_by_ref :: proc(xs: []u64) where
	#mut xs,
	#pre len(xs) >= 1
{
	for &x in xs {
		x = x | 1
	}
}
EOF
sp_out="$("$ODIN_BIN" verify "$TMP_DIR/spread_and_ref_pass.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "spread_and_ref_pass failed: $sp_out"
echo "$sp_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "spread_and_ref_pass bad summary: $sp_out"

cat > "$TMP_DIR/spread_and_ref_neg.odin" << 'EOF'
#+verify
package spread_and_ref_neg

bad_spread_len :: proc(s: ^[dynamic]u64, xs: []u64) where
	#mut  s,
	#post len(s^) == #old(len(s^)) + 1
{
	_, _ = append(s, ..xs)
}

bad_str_len :: proc(s: ^[dynamic]u8) where
	#mut  s,
	#post len(s^) == #old(len(s^)) + 4
{
	_, _ = append(s, "hello")
}
EOF
spn_json="$("$ODIN_BIN" verify "$TMP_DIR/spread_and_ref_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
for pname in ["bad_spread_len", "bad_str_len"]:
    hits = [r for r in d["results"] if r["status"] == "refuted" and pname in r["proc"]]
    assert hits, (pname, d["results"])
' "$spn_json" || fail "spread_and_ref_neg validation failed: $spn_json"
pass "spread append, string append, and for-& verification (positive + negative)"

# 13. #+verify strict enforcement (positive + negative tests)
cat > "$TMP_DIR/strict_ok.odin" << 'EOF'
#+verify strict
package strict_ok
@(pure)
safe_add :: proc(a, b: u64) -> (r: u64) where
	#pre  a <= max(u64) - b,
	#post r == a + b
{
	return a + b
}
main :: proc() {
	x := safe_add(10, 20)
	if x != 30 do panic("bad")
}
EOF
st_ok_out="$("$ODIN_BIN" verify "$TMP_DIR/strict_ok.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"
echo "$st_ok_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "strict_ok failed: $st_ok_out"
"$ODIN_BIN" build "$TMP_DIR/strict_ok.odin" -file -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/strict_ok_bin" >/dev/null
"$TMP_DIR/strict_ok_bin"

cat > "$TMP_DIR/strict_reject_trusted.odin" << 'EOF'
#+verify strict
package strict_reject_trusted
@(trusted)
escape :: proc(x: u64) -> u64 {
	return x
}
EOF
if st1_out="$("$ODIN_BIN" verify "$TMP_DIR/strict_reject_trusted.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "strict @(trusted) unexpectedly succeeded: $st1_out"
fi
echo "$st1_out" | grep -q "@(trusted).*forbidden.*strict" || fail "strict @(trusted) wrong error: $st1_out"

cat > "$TMP_DIR/strict_reject_transmute.odin" << 'EOF'
#+verify strict
package strict_reject_transmute
bad_tx :: proc(x: i64) -> u64 {
	return transmute(u64)x
}
EOF
if st2_out="$("$ODIN_BIN" verify "$TMP_DIR/strict_reject_transmute.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "strict transmute unexpectedly succeeded: $st2_out"
fi
echo "$st2_out" | grep -q "transmute.*forbidden.*strict" || fail "strict transmute wrong error: $st2_out"

cat > "$TMP_DIR/strict_reject_ptrcast.odin" << 'EOF'
#+verify strict
package strict_reject_ptrcast
bad_ptr :: proc(p: ^u64) -> rawptr {
	return cast(rawptr)p
}
EOF
if st3_out="$("$ODIN_BIN" verify "$TMP_DIR/strict_reject_ptrcast.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "strict pointer cast unexpectedly succeeded: $st3_out"
fi
echo "$st3_out" | grep -q "Pointer or rawptr cast.*forbidden.*strict" || fail "strict pointer cast wrong error: $st3_out"

cat > "$TMP_DIR/strict_reject_callconv.odin" << 'EOF'
#+verify strict
package strict_reject_callconv
f1 :: proc(p: ^u64) -> rawptr { return rawptr(p) }
f2 :: proc(p: ^u64) -> uintptr { return uintptr(p) }
f3 :: proc(p: rawptr) -> ^u64 { return auto_cast p }
EOF
if st4_out="$("$ODIN_BIN" verify "$TMP_DIR/strict_reject_callconv.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "strict call-syntax/auto_cast pointer casts unexpectedly succeeded: $st4_out"
fi
cnt4="$(echo "$st4_out" | grep -c "Pointer or rawptr cast.*forbidden.*strict" || true)"
[ "$cnt4" -eq 3 ] || fail "strict call-syntax/auto_cast expected 3 errors, got $cnt4: $st4_out"

cat > "$TMP_DIR/strict_reject_anon_and_global.odin" << 'EOF'
#+verify strict
package strict_reject_anon_and_global
g_bad: u64 = transmute(u64)i64(-1)
f_anon :: proc(x: i64) -> u64 {
	g := proc(v: i64) -> u64 { return transmute(u64)v }
	return g(x)
}
f_trusted_anon :: proc(x: u64) -> u64 {
	@(trusted)
	g :: proc(v: u64) -> u64 { return v }
	return g(x)
}
helper_err :: proc(p: rawptr) -> (u64, bool) { return 0, true }
f_or_ret :: proc(p: ^u64) -> (r: u64, ok: bool) {
	v := helper_err(cast(rawptr)p) or_return
	return v, true
}
EOF
if st5_out="$("$ODIN_BIN" verify "$TMP_DIR/strict_reject_anon_and_global.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "strict anon/global/or_return unexpectedly succeeded: $st5_out"
fi
echo "$st5_out" | grep -q "g_bad" || fail "strict global transmute missing: $st5_out"
echo "$st5_out" | grep -q "transmute(u64)v" || fail "strict anon transmute missing: $st5_out"
echo "$st5_out" | grep -q "@(trusted).*forbidden.*strict" || fail "strict local @(trusted) missing: $st5_out"
echo "$st5_out" | grep -q "or_return" || fail "strict or_return pointer cast missing: $st5_out"
pass "#+verify strict enforcement (positive + @(trusted)/transmute/ptr-cast/anon/global/or_return negatives)"

# 14. Phase 2 positive suite (dependent handles, #grows element preservation, ptr alias write-through & switch/for merge, polymorphic procs, multi-element append)
p2_out="$("$ODIN_BIN" verify "$SCRIPT_DIR/phase2_pass" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "phase2_pass verify failed: $p2_out"
echo "$p2_out"
echo "$p2_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phase2_pass verify bad summary: $p2_out"
"$ODIN_BIN" build "$SCRIPT_DIR/phase2_pass" -out:"$TMP_DIR/phase2_pass_bin" || fail "phase2_pass build failed"
p2_run="$("$TMP_DIR/phase2_pass_bin")"
echo "$p2_run" | grep -q "phase2_ok=true u=10 s=50 w=22 l=5" || fail "phase2_pass runtime mismatch: $p2_run"
pass "phase2_pass verify + erasure build & run"

# 15. Phase 2 negative suite (dep-type OOB, #grows element clobber, conservative alias write, poly bug)
cat > "$TMP_DIR/p2_neg_dep.odin" << 'EOF'
#+verify
package p2_neg_dep
Value_Id :: distinct u32
Fn :: struct { values: [dynamic]u64 }
Valid_Id :: Value_Id(fn: ^Fn) [ int(it) < len(fn.values) ]
get_val :: proc(fn: ^Fn, id: Valid_Id(fn)) -> u64 { return fn.values[id] }
bad_caller :: proc(fn: ^Fn, id: Value_Id) -> u64 {
	return get_val(fn, id)
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/p2_neg_dep.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "p2_neg_dep unexpectedly passed: $out"
fi
echo "$out" | grep -q "refinement" || fail "p2_neg_dep wrong diagnostic: $out"

cat > "$TMP_DIR/p2_neg_grows_clobber.odin" << 'EOF'
#+verify
package p2_neg_grows_clobber
clobber :: proc(arr: ^[dynamic]u64, v: u64) where
	#mut arr,
	#grows arr
{
	_, _ = append(arr, v)
	if len(arr) > 1 {
		arr[0] = v + 1
	}
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/p2_neg_grows_clobber.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "p2_neg_grows_clobber unexpectedly passed: $out"
fi
echo "$out" | grep -q "preserves existing elements" || fail "p2_neg_grows_clobber wrong diagnostic: $out"

cat > "$TMP_DIR/p2_neg_alias_merge.odin" << 'EOF'
#+verify
package p2_neg_alias_merge
Pair :: struct { a: u64, b: u64 }
bad_merge :: proc(tag: u8) -> u64 {
	s := Pair{a = 1, b = 2}
	p := &s.a
	switch tag {
	case 1:
		p = &s.b
	}
	p^ = 99
	return s.a
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/p2_neg_alias_merge.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "p2_neg_alias_merge unexpectedly passed: $out"
fi
echo "$out" | grep -q "conservatively merged pointer alias" || fail "p2_neg_alias_merge wrong diagnostic: $out"

cat > "$TMP_DIR/p2_neg_poly.odin" << 'EOF'
#+verify
package p2_neg_poly
bad_poly :: proc($T: typeid, a: T, b: T) -> (r: T) where
	#post r >= a && r >= b
{
	return a
}
caller :: proc(x: u32, y: u32) -> u32 {
	return bad_poly(u32, x, y)
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/p2_neg_poly.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "p2_neg_poly unexpectedly passed: $out"
fi
echo "$out" | grep -q "postcondition" || fail "p2_neg_poly wrong diagnostic: $out"
pass "phase2_neg (dep-handle OOB, #grows clobber, conservative alias write, poly bug)"

# 16. Phase 3 positive suite (Spec_Map lowering & framing, slice.sort/sort_by sortedness + permutation, parallel VC solving)
p3_out="$("$ODIN_BIN" verify "$SCRIPT_DIR/phase3_pass" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "phase3_pass verify failed: $p3_out"
echo "$p3_out"
echo "$p3_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phase3_pass verify bad summary: $p3_out"
"$ODIN_BIN" build "$SCRIPT_DIR/phase3_pass" -out:"$TMP_DIR/phase3_pass_bin" || fail "phase3_pass build failed"
p3_run="$("$TMP_DIR/phase3_pass_bin")"
echo "$p3_run" | grep -q "phase3_ok=true sorted=\[10, 20, 30\]" || fail "phase3_pass runtime mismatch: $p3_run"
pass "phase3_pass verify + erasure build & run"

# 17. Phase 3 negative suite (map duplicate-key len bug, sort strict-less bug)
cat > "$TMP_DIR/p3_neg_map.odin" << 'EOF'
#+verify
package p3_neg_map
bad_map_len :: proc(m: ^map[u64]u32, k: u64, v: u32) where
	#mut m,
	#pre len(m^) < 1000,
	#post len(m^) == #old(len(m^)) + 1
{
	m^[k] = v
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/p3_neg_map.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "p3_neg_map unexpectedly passed: $out"
fi
echo "$out" | grep -q "postcondition" || fail "p3_neg_map wrong diagnostic: $out"

cat > "$TMP_DIR/p3_neg_sort.odin" << 'EOF'
#+verify
package p3_neg_sort
import "core:slice"
bad_strict_sort :: proc(s: []u64) where
	#mut s,
	#post #forall i in 0 ..< len(s): #forall j in 0 ..< len(s): i < j => s[i] < s[j]
{
	slice.sort(s)
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/p3_neg_sort.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "p3_neg_sort unexpectedly passed: $out"
fi
echo "$out" | grep -q "postcondition" || fail "p3_neg_sort wrong diagnostic: $out"
pass "phase3_neg (map duplicate-key len bug, sort strict-less bug)"

# 18. Soundness regression suite (loop alias rebinding, diff-root/uninit alias merge write+read+append, map len==0/max consistency, unreachable() dead-path proof)
cat > "$TMP_DIR/reg_loop_alias.odin" << 'EOF'
#+verify
package reg_loop_alias
bad_loop_alias :: proc() -> (res: u64) where #post res == 2 {
	x: u64 = 1; y: u64 = 2
	p := &x
	for i := 0; i < 2; i += 1 where #inv 0 <= i && i <= 2, #inv y == 2, #decreases 2 - i {
		p^ = 99
		p = &y
	}
	return y
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_loop_alias.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_loop_alias unexpectedly passed: $out"
fi
echo "$out" | grep -q "conservatively merged pointer alias" || fail "reg_loop_alias wrong diagnostic: $out"

cat > "$TMP_DIR/reg_diff_root_write.odin" << 'EOF'
#+verify
package reg_diff_root_write
bad_diff_root :: proc(c: bool) -> (res: u64) where #post res == 3 {
	x: u64 = 1; y: u64 = 2
	p := &x
	if c { p = &y }
	p^ = 99
	return x + y
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_diff_root_write.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_diff_root_write unexpectedly passed: $out"
fi
echo "$out" | grep -q "conservatively merged pointer alias" || fail "reg_diff_root_write wrong diagnostic: $out"

cat > "$TMP_DIR/reg_branch_uninit.odin" << 'EOF'
#+verify
package reg_branch_uninit
bad_uninit_branch :: proc(c: bool) -> (res: u64) where #post res == 3 {
	x: u64 = 1; y: u64 = 2
	p: ^u64
	if c { p = &x } else { p = &y }
	p^ = 99
	return x + y
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_branch_uninit.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_branch_uninit unexpectedly passed: $out"
fi
echo "$out" | grep -q "conservatively merged pointer alias" || fail "reg_branch_uninit wrong diagnostic: $out"

cat > "$TMP_DIR/reg_stale_read.odin" << 'EOF'
#+verify
package reg_stale_read
bad_stale_read :: proc(c: bool) -> (res: u64) where #pre !c, #post res == 1 {
	x: u64 = 1; y: u64 = 2
	p := &x
	if c { p = &y }
	x = 50
	return p^
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_stale_read.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_stale_read unexpectedly passed: $out"
fi
echo "$out" | grep -q "cannot read through conservatively merged pointer alias" || fail "reg_stale_read wrong diagnostic: $out"

cat > "$TMP_DIR/reg_append_alias.odin" << 'EOF'
#+verify
package reg_append_alias
bad_append_alias :: proc() -> (res: int) where #post res == 0 {
	a: [dynamic]u64; b: [dynamic]u64
	p := &a
	p = &b
	if false { p = &a }
	_, _ = append(p, 1)
	return len(a) + len(b)
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_append_alias.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_append_alias unexpectedly passed: $out"
fi
echo "$out" | grep -q "conservatively merged pointer alias" || fail "reg_append_alias wrong diagnostic: $out"

cat > "$TMP_DIR/reg_map_invariants.odin" << 'EOF'
#+verify
package reg_map_invariants
map_zero_has :: proc(m: map[u64]u32, k: u64) where
	#pre len(m) == 0,
	#post k not_in m
{}
map_del_exact :: proc(m: ^map[u64]u32, k: u64) where
	#mut m,
	#pre k in m^,
	#post len(m^) == #old(len(m^)) - 1,
	#post len(m^) >= 0
{
	delete_key(m, k)
}
EOF
out="$("$ODIN_BIN" verify "$TMP_DIR/reg_map_invariants.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "reg_map_invariants failed: $out"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "reg_map_invariants bad summary: $out"

cat > "$TMP_DIR/reg_map_max_sat.odin" << 'EOF'
#+verify
package reg_map_max_sat
map_max_not_false :: proc(m: ^map[u64]u32, k: u64, v: u32) where
	#mut m,
	#pre len(m^) == max(int) && k not_in m^,
	#post false
{
	m^[k] = v
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_map_max_sat.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_map_max_sat unexpectedly passed: $out"
fi
echo "$out" | grep -q "postcondition" || fail "reg_map_max_sat wrong diagnostic: $out"

cat > "$TMP_DIR/reg_unreachable.odin" << 'EOF'
#+verify
package reg_unreachable
@(pure)
ok_unreach :: proc(x: u8) -> (r: u8) where
	#pre x == 0 || x == 1,
	#post r == x
{
	switch x {
	case 0: return 0
	case 1: return 1
	}
	unreachable()
}
EOF
out="$("$ODIN_BIN" verify "$TMP_DIR/reg_unreachable.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "reg_unreachable failed: $out"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "reg_unreachable bad summary: $out"

cat > "$TMP_DIR/reg_unreachable_bad.odin" << 'EOF'
#+verify
package reg_unreachable_bad
@(pure)
bad_unreach :: proc(x: u8) -> (r: u8) {
	switch x { case 0: return 0 }
	unreachable()
}
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/reg_unreachable_bad.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "reg_unreachable_bad unexpectedly passed: $out"
fi
echo "$out" | grep -q "unreachable code reached" || fail "reg_unreachable_bad wrong diagnostic: $out"
pass "soundness_regressions (loop/diff-root/uninit/read/append aliases, map len==0 & max consistency, unreachable())"

# 17. Phase 4 production-compiler features (positive + negative)
cat > "$TMP_DIR/phase4_pass.odin" << 'EOF'
#+verify
package phase4_pass

import "base:intrinsics"

Rec_Idx :: distinct u32
Typ_Idx :: distinct u32

Base_Union :: union #no_nil {
	Rec_Idx,
	Typ_Idx,
}

Fail_Detail :: struct { code: u32 }
Nested_Err :: union #shared_nil { Maybe(Fail_Detail) }

Bf_Flags :: bit_field u8 {
	lo: u8 | 4,
	hi: u8 | 4,
}

Color :: enum u8 { Red = 0, Green = 1, Blue = 2 }
Reg_Mask :: distinct [4]u64

@(ghost, pure)
base_is_rec :: proc(u: Base_Union) -> bool {
	switch _ in u {
	case Rec_Idx: return true
	case Typ_Idx: return false
	}
	return false
}

@(pure)
unwrap_base :: proc(u: Base_Union) -> (r: u32) where
	#post base_is_rec(u) => r == 1,
	#post !base_is_rec(u) => r == 2
{
	switch _ in u {
	case Rec_Idx: return 1
	case Typ_Idx: return 2
	}
	unreachable()
}

@(pure)
nested_err_make :: proc(c: u32) -> (e: Nested_Err) where
	#post e != nil
{
	return Fail_Detail{code = c}
}

@(pure)
nested_err_code :: proc(e: Nested_Err) -> u32 where
	#pre e != nil
{
	switch w in e {
	case Maybe(Fail_Detail):
		v := w.(Fail_Detail)
		return v.code
	}
	unreachable()
}

defer_lifo :: proc() -> (r: u64) where
	#post r == 20
{
	x: u64 = 1
	{
		defer x *= 2
		defer x += 9
	}
	return x
}

or_return_test :: proc(x: u64) -> (r: u64, ok: bool) where
	#post ok => r == x + 1
{
	helper :: proc(v: u64) -> (res: u64, good: bool) where
		#post good => (res == v && res < max(u64))
{
		if v == max(u64) do return 0, false
		return v, true
	}
	a := helper(x) or_return
	return a + 1, true
}

@(pure)
or_else_test :: proc(m: Maybe(u32)) -> (r: u32) where
	#post (m == nil) => r == 7
{
	return m.? or_else 7
}

@(pure)
bit_intrinsics :: proc(x: u32) -> (a, b: u32) where
	#post a == x && b == x
{
	return intrinsics.reverse_bits(intrinsics.reverse_bits(x)),
	       intrinsics.byte_swap(intrinsics.byte_swap(x))
}

@(pure)
float_bit_roundtrip :: proc(bits: u64) -> (out: u64) where
	#post out == bits
{
	f := transmute(f64)bits
	return transmute(u64)f
}

zero_make_test :: proc(n: int) -> (r: u64) where
	#pre n >= 1,
	#post r == 0
{
	buf := make([]u64, n)
	defer delete(buf)
	return buf[0]
}

@(pure)
bitfield_read :: proc(f: Bf_Flags) -> u8 {
	return f.lo
}

@(pure)
fixed_array_bitwise :: proc(a, b: Reg_Mask) -> (c: Reg_Mask) where
	#post c[0] == (a[0] & b[0])
{
	return a & b
}

enum_and_reverse_for :: proc(s: []u64) -> (sum: u64) {
	seen: bit_set[Color]
	for col in Color {
		seen += {col}
	}
	_ = seen
	#reverse for v in s {
		sum = sum ~ v
	}
	return sum
}

Box :: struct { val: u64 }
@(pure)
read_box :: proc(b: ^Box) -> (v: u64) where
	#post v == b.val
{
	return b.val
}

pure_loop_no_havoc :: proc(b: ^Box, n: int) -> (r: u64) where
	#pre n >= 0 && b.val == 42,
	#post r == 42
{
	acc: u64 = 42
	for i in 0 ..< n where
		#inv 0 <= i && i <= n,
		#inv acc == 42
{
		acc = read_box(b)
	}
	return acc
}

main :: proc() {
	if defer_lifo() != 20 do panic("defer")
	a, b := bit_intrinsics(0x12345678)
	if a != 0x12345678 || b != 0x12345678 do panic("bits")
	if float_bit_roundtrip(0x3ff0000000000000) != 0x3ff0000000000000 do panic("float")
	if unwrap_base(Rec_Idx(5)) != 1 || unwrap_base(Typ_Idx(5)) != 2 do panic("distinct")
}
EOF
p4_out="$("$ODIN_BIN" verify "$TMP_DIR/phase4_pass.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "phase4_pass verify failed: $p4_out"
echo "$p4_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phase4_pass bad summary: $p4_out"
"$ODIN_BIN" build "$TMP_DIR/phase4_pass.odin" -file -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/phase4_pass_bin" >/dev/null
"$TMP_DIR/phase4_pass_bin"
pass "phase4_pass verify + erasure build & run"

cat > "$TMP_DIR/phase4_neg.odin" << 'EOF'
#+verify
package phase4_neg

import "base:intrinsics"

bad_defer_order :: proc() -> (r: u64) where #post r == 11 {
	x: u64 = 1
	{
		defer x *= 2
		defer x += 9
	}
	return x
}

@(pure)
bad_bswap :: proc(x: u32) -> (r: u32) where #post r == x {
	return intrinsics.byte_swap(x)
}

Rec_A :: distinct u32
Rec_B :: distinct u32
U_AB :: union #no_nil { Rec_A, Rec_B }

@(pure)
bad_distinct_switch :: proc(u: U_AB) -> (r: u32) where #post r == 1 {
	switch _ in u {
	case Rec_A: return 1
	case Rec_B: return 2
	}
	unreachable()
}
EOF
p4n_json="$("$ODIN_BIN" verify "$TMP_DIR/phase4_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache -verify-format:json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
for pname in ["bad_defer_order", "bad_bswap", "bad_distinct_switch"]:
    hits = [r for r in d["results"] if r["status"] == "refuted" and pname in r["proc"]]
    assert hits, (pname, d["results"])
' "$p4n_json" || fail "phase4_neg validation failed: $p4n_json"
pass "phase4_neg (defer LIFO bug, byte_swap bug, distinct union tag bug)"

cat > "$TMP_DIR/phase4b_pass.odin" << 'EOF'
#+verify
package phase4b_pass

import "base:intrinsics"
import "core:fmt"
import "core:slice"

switch_fallthrough_ok :: proc(x: int) -> (r: int) where
	#post x == 1 => r == 30,
	#post x == 2 => r == 20
{
	acc := 0
	switch x {
	case 1:
		acc = 10
		fallthrough
	case 2:
		acc += 20
	}
	return acc
}

Bit_Item :: enum u8 { A = 0, B = 1, C = 2 }

reverse_bitset_ok :: proc(s: bit_set[Bit_Item]) -> (prev: int) where
	#post prev >= 0
{
	prev = 10
	#reverse for item in s where
		#inv prev >= 0
{
		assert(int(item) >= 0)
		prev = int(item)
	}
	return prev
}

branch_shadow_preserve :: proc(c: bool) -> (r: int) where
	#post r == 42
{
	x: int = 42
	if c {
		x: bool = true
		_ = x
	}
	return x
}

keyed_array_ok :: proc() -> (a, b: int) where
	#post a == 0 && b == 99
{
	arr := [4]int{2 = 99}
	return arr[0], arr[2]
}

long_string_len_ok :: proc() -> (n: int) where
	#post n == 80
{
	s :: "01234567890123456789012345678901234567890123456789012345678901234567890123456789"
	return len(s)
}

Big_State :: struct {
	f0, f1, f2, f3, f4, f5, f6, f7, f8, f9: u64,
	g0, g1, g2, g3, g4, g5, g6, g7, g8, g9: u64,
	h0, h1, h2, h3, h4, h5, h6, h7, h8, h9: []u64,
	count: int,
}

big_state_read :: proc(s: ^Big_State) -> (r: int) where
	#pre s != nil,
	#pre s.count >= 0 && s.count < 100,
	#post r == s.count + 1
{
	return s.count + 1
}

big_state_caller :: proc(s: ^Big_State) -> (r: int) where
	#pre s != nil,
	#pre s.count >= 0 && s.count < 100,
	#post r == s.count + 1
{
	return big_state_read(s)
}

named_default_helper :: proc(a: int = 10, b: int = 20, c: int = 30) -> (r: int) where
	#pre a >= 0 && a <= 100 && b >= 0 && b <= 100 && c >= 0 && c <= 100,
	#post r == a + b * 2 + c * 3
{
	return a + b * 2 + c * 3
}

named_default_ok :: proc() -> (r: int) where
	#post r == 10 + 20 * 2 + 5 * 3
{
	return named_default_helper(c = 5)
}

defer_nested_block_ok :: proc(x: int) -> (r: int) where
	#pre x >= 0 && x < 100,
	#post r == x
{
	tmp := 0
	defer {
		if x > 0 {
			inner := x
			tmp = inner
		}
	}
	return x
}

@(pure)
step_cond :: proc(i: int) -> (ok: bool) where
	#post ok == (i < 5)
{
	return i < 5
}

loop_call_cond_ok :: proc() -> (r: int) where
	#post 0 <= r && r <= 5
{
	i := 0
	for step_cond(i) where #inv 0 <= i && i <= 5 {
		i += 1
	}
	return i
}

Counter_Iter :: struct { cur, limit: int }

counter_next :: proc(it: ^Counter_Iter) -> (val: int, ok: bool) where
	#mut it,
	#pre it != nil,
	#pre 0 <= it.cur && it.cur <= it.limit && it.limit <= 100,
	#post 0 <= it.cur && it.cur <= it.limit && it.limit == #old(it.limit),
	#post !ok || (0 <= val && val < it.limit)
{
	if it.cur >= it.limit do return 0, false
	val = it.cur
	it.cur += 1
	return val, true
}

iter_for_in_ok :: proc() -> (last: int) where
	#post 0 <= last && last <= 10
{
	it := Counter_Iter{cur = 0, limit = 10}
	last = 0
	for v in counter_next(&it) where
		#inv 0 <= it.cur && it.cur <= it.limit && it.limit == 10,
		#inv 0 <= last && last <= 10
{
		if v >= 0 && v <= 10 do last = v
	}
	return last
}

ptr_return_nil_post_ok :: proc(xs: []Counter_Iter, want: int) -> (found: ^Counter_Iter) where
	#post found == nil || found.limit == want
{
	for &x in xs {
		if x.limit == want do return &x
	}
	return nil
}

ptr_return_nil_caller_ok :: proc(xs: []Counter_Iter, want: int) -> (r: int) where
	#pre want >= 0 && want <= 100,
	#post r == 0 || r == want
{
	p := ptr_return_nil_post_ok(xs, want)
	if p == nil do return 0
	return p.limit
}

overflow_intrinsics_ok :: proc(a, b: u32, x, y: u8) -> (ok: bool) where
	#post ok == true
{
	s, add_ov := intrinsics.overflow_add(a, b)
	if !add_ov do assert(u64(s) == u64(a) + u64(b))
	d, sub_ov := intrinsics.overflow_sub(a, b)
	if !sub_ov do assert(a >= b && u64(d) + u64(b) == u64(a))
	p, mul_ov := intrinsics.overflow_mul(x, y)
	if !mul_ov do assert(u16(p) == u16(x) * u16(y))
	return true
}

stdlib_models_ok :: proc(xs: []u32) -> (n: int) where
	#post n == 0 || n == len(xs)
{
	cloned, err := slice.clone(xs, context.allocator)
	if err != nil do return 0
	defer delete(cloned)
	m: map[u32]u32
	defer delete(m)
	if map_insert(&m, u32(7), u32(42)) != nil {
		assert(m[7] == 42)
	}
	msg := fmt.tprintf("items=%d", len(cloned))
	assert(len(msg) > 0)
	return len(cloned)
}

main :: proc() {
	if switch_fallthrough_ok(1) != 30 || switch_fallthrough_ok(2) != 20 do panic("ft")
	if reverse_bitset_ok({.A, .C}) < 0 do panic("rev")
	if branch_shadow_preserve(true) != 42 do panic("shadow")
	a, b := keyed_array_ok()
	if a != 0 || b != 99 do panic("keyed")
	if long_string_len_ok() != 80 do panic("str")
	if named_default_ok() != 65 do panic("named")
	if defer_nested_block_ok(7) != 7 do panic("defer")
	lc := loop_call_cond_ok()
	if lc < 0 || lc > 5 do panic("loop_cond")
	it_r := iter_for_in_ok()
	if it_r < 0 || it_r > 10 do panic("iter")
	if !overflow_intrinsics_ok(max(u32), 1, 200, 2) do panic("ovf")
	arr := [2]u32{1, 2}
	sm := stdlib_models_ok(arr[:])
	if sm != 0 && sm != 2 do panic("stdlib")
}
EOF
p4b_out="$("$ODIN_BIN" verify "$TMP_DIR/phase4b_pass.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "phase4b_pass verify failed: $p4b_out"
echo "$p4b_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phase4b_pass bad summary: $p4b_out"
"$ODIN_BIN" build "$TMP_DIR/phase4b_pass.odin" -file -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/phase4b_pass_bin" >/dev/null
"$TMP_DIR/phase4b_pass_bin"
pass "phase4b_pass verify + erasure build & run"

cat > "$TMP_DIR/phase4b_neg.odin" << 'EOF'
#+verify
package phase4b_neg

import "base:intrinsics"

bad_fallthrough_div0 :: proc(x: int) -> int {
	d := 1
	switch x {
	case 1:
		d = 0
		fallthrough
	case 2:
		return 10 / d
	}
	return 0
}

Bit_Item2 :: enum u8 { A = 0, B = 1, C = 2 }

bad_reverse_bitset :: proc(s: bit_set[Bit_Item2]) -> (last: int) where
	#pre .A in s && .C in s,
	#post last == 2
{
	last = -1
	#reverse for item in s {
		last = int(item)
	}
	return last
}

NonNeg :: int[it >= 0]

bad_defer_refinement :: proc(p: ^NonNeg) where #mut p {
	defer p^ = -1
	p^ = 5
}

Pair :: struct { a, b: u64 }

bad_pruned_struct_eq :: proc(p: Pair) -> (r: bool) where
	#post r == true
{
	q := p
	q.b = p.b ~ 1
	return p == q
}

named_pre_callee :: proc(a: int = 1, b: int = 1) -> int where
	#pre b != 0
{
	return a / b
}

bad_named_arg_order :: proc() -> int {
	return named_pre_callee(b = 0, a = 5)
}

non_nil_ptr_callee :: proc(p: ^Pair) -> u64 where
	#pre p != nil
{
	return p.a
}

bad_pass_nil_ptr :: proc() -> u64 {
	return non_nil_ptr_callee(nil)
}

bad_overflow_add_claim :: proc(a, b: u32) -> (r: u32) where
	#post u64(r) == u64(a) + u64(b)
{
	s, _ := intrinsics.overflow_add(a, b)
	return s
}
EOF
p4bn_json="$("$ODIN_BIN" verify "$TMP_DIR/phase4b_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache -verify-format:json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
for pname in ["bad_fallthrough_div0", "bad_reverse_bitset", "bad_defer_refinement", "bad_pruned_struct_eq", "bad_named_arg_order", "bad_pass_nil_ptr", "bad_overflow_add_claim"]:
    hits = [r for r in d["results"] if r["status"] == "refuted" and pname in r["proc"]]
    assert hits, (pname, d["results"])
' "$p4bn_json" || fail "phase4b_neg validation failed: $p4bn_json"
pass "phase4b_neg (fallthrough div0, #reverse range, defer refinement, pruned struct eq, named arg order, nil ptr, overflow_add)"

cat > "$TMP_DIR/phase4b_pure_icall_neg.odin" << 'EOF'
#+verify
package phase4b_pure_icall_neg

@(pure)
bad_pure_icall :: proc(f: proc(int) -> int, x: int) -> int {
	return f(x)
}
EOF
if "$ODIN_BIN" verify "$TMP_DIR/phase4b_pure_icall_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache >/dev/null 2>&1; then
	fail "expected indirect call inside @(pure) to be rejected"
fi
pass "phase4b_pure_icall_neg (indirect call rejected inside @(pure))"

cat > "$TMP_DIR/phase4c_pass.odin" << 'EOF'
#+verify
package phase4c_pass

import "base:runtime"
import "core:encoding/json"
import "core:math/bits"

Hdr :: struct #packed {
	magic: u32,
	flags: u32,
}

Node :: struct {
	val:      int,
	children: [dynamic]Node,
}

take_cb :: proc(cb: proc "contextless" (u32) -> u32, x: u32) -> u32 where
	#pre cb != nil
{
	return cb(x)
}

imported_proc_val_ok :: proc(x: u32) -> u32 {
	return take_cb(bits.from_be_u32, x)
}

raw_data_read_ok :: proc(buf: []u8, off: int) -> (ok: bool, magic: u32) where
	#pre off >= 0 && off <= len(buf) && len(buf) - off >= size_of(Hdr),
	#post ok == true
{
	h := (^Hdr)(raw_data(buf[off:]))
	assert(h != nil)
	return true, h.magic
}

raw_data_write_preserves_len :: proc(buf: ^[dynamic]u8, val: Hdr) where
	#mut buf,
	#pre len(buf^) >= size_of(Hdr),
	#post len(buf^) == #old(len(buf^))
{
	(^Hdr)(raw_data(buf^[:]))^ = val
}

rawptr_cast_ok :: proc(user: rawptr) -> (r: u32) {
	if user == nil {
		return 0
	}
	h := cast(^Hdr)user
	assert(h != nil)
	return h.magic
}

rawptr_nil_back_ok :: proc(user: rawptr) -> (r: u32) {
	h := cast(^Hdr)user
	if h == nil {
		return 0
	}
	assert(user != nil)
	return h.flags
}

var_sum_first :: proc(xs: ..u8) -> (n: int, first: u8) where
	#pre len(xs) <= 8,
	#post n == len(xs),
	#post len(xs) >= 1 => first == xs[0]
{
	if len(xs) == 0 {
		return 0, 0
	}
	return len(xs), xs[0]
}

variadic_calls_ok :: proc() -> (r: int) where
	#post r == 10
{
	n0, _ := var_sum_first()
	assert(n0 == 0)
	n3, f3 := var_sum_first(7, 8, 9)
	assert(n3 == 3 && f3 == 7)
	return n3 + int(f3)
}

json_value_ok :: proc(v: json.Value) -> (r: int) where
	#post r >= 0
{
	if obj, ok := v.(json.Object); ok {
		return len(obj)
	}
	if arr, ok := v.(json.Array); ok {
		return len(arr)
	}
	return 0
}

json_wrap_ok :: proc() -> (ok: bool) where
	#post ok == true
{
	v: json.Value = json.Integer(42)
	iv, is_int := v.(json.Integer)
	assert(is_int && iv == 42)
	return is_int
}

rec_struct_ok :: proc(n: Node) -> (r: int) where
	#post r == 99
{
	m := n
	m.val = 99
	return m.val
}

context_assign_and_local_struct_ok :: proc(a: runtime.Allocator) -> (r: int) where
	#post r == 7
{
	Local_Pair :: struct {
		x: int,
		y: int,
	}
	saved := context.allocator
	context.allocator = a
	defer context.allocator = saved
	p := Local_Pair{x = 3, y = 4}
	return p.x + p.y
}

map_addr_index_ok :: proc(m: ^map[u64]u32, k: u64) -> (r: u32) where
	#mut m,
	#pre k in m^ && m^[k] < max(u32),
	#post m^[k] == #old(m^[k]) + 1 && r == m^[k]
{
	if p, ok := &m^[k]; ok {
		assert(p != nil)
		p^ += 1
		return p^
	}
	unreachable()
}

main :: proc() {
	_ = imported_proc_val_ok(0x01020304)
	buf := [8]u8{}
	ok, _ := raw_data_read_ok(buf[:], 0)
	if !ok do panic("raw")
	if variadic_calls_ok() != 10 do panic("var")
	if !json_wrap_ok() do panic("json")
	if rec_struct_ok(Node{}) != 99 do panic("node")
	if context_assign_and_local_struct_ok(context.allocator) != 7 do panic("ctx")
}
EOF
p4c_out="$("$ODIN_BIN" verify "$TMP_DIR/phase4c_pass.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)" || fail "phase4c_pass verify failed: $p4c_out"
echo "$p4c_out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phase4c_pass bad summary: $p4c_out"
"$ODIN_BIN" build "$TMP_DIR/phase4c_pass.odin" -file -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/phase4c_pass_bin" >/dev/null
"$TMP_DIR/phase4c_pass_bin"
pass "phase4c_pass verify + erasure build & run"

cat > "$TMP_DIR/phase4c_neg.odin" << 'EOF'
#+verify
package phase4c_neg

import "core:encoding/json"

Hdr :: struct #packed {
	magic: u32,
	flags: u32,
}

Node :: struct {
	val:      int,
	children: [dynamic]Node,
}

bad_raw_cast_oob :: proc(buf: []u8) -> u32 where
	#pre len(buf) >= 4
{
	h := (^Hdr)(raw_data(buf))
	return h.magic
}

bad_raw_write_stale :: proc(buf: []u8) where
	#mut buf,
	#pre len(buf) >= 4,
	#post buf[0] == 0
{
	buf[0] = 0
	p := (^u32)(raw_data(buf))
	p^ = 0x12345678
}

bad_rawptr_nil_claim :: proc(user: rawptr) {
	if user == nil {
		h := cast(^Hdr)user
		assert(h != nil)
	}
}

var_max4 :: proc(xs: ..u8) -> (r: int) where
	#pre len(xs) <= 4,
	#post r == len(xs)
{
	return len(xs)
}

bad_variadic_pre :: proc() -> int {
	return var_max4(1, 2, 3, 4, 5)
}

bad_json_tag_claim :: proc() -> (ok: bool) where
	#post ok == true
{
	v: json.Value = json.Integer(42)
	_, is_obj := v.(json.Object)
	return is_obj
}

bad_rec_struct_val :: proc(n: Node) -> (r: int) where
	#post r == 6
{
	m := n
	m.val = 5
	return m.val
}

bad_map_addr_ovf :: proc(m: ^map[u64]u32, k: u64) where
	#mut m
{
	if p, ok := &m^[k]; ok {
		p^ += 1
	}
}
EOF
p4cn_json="$("$ODIN_BIN" verify "$TMP_DIR/phase4c_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache -verify-format:json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
for pname in ["bad_raw_cast_oob", "bad_raw_write_stale", "bad_rawptr_nil_claim", "bad_variadic_pre", "bad_json_tag_claim", "bad_rec_struct_val", "bad_map_addr_ovf"]:
    hits = [r for r in d["results"] if r["status"] == "refuted" and pname in r["proc"]]
    assert hits, (pname, d["results"])
' "$p4cn_json" || fail "phase4c_neg validation failed: $p4cn_json"
pass "phase4c_neg (raw_data OOB, raw write stale, rawptr nil, variadic pre, recursive json tag, recursive struct, map addr ovf)"

# Legacy v1 surface rejection: [ ... ] clause blocks and spec/proof/model keywords
cat > "$TMP_DIR/legacy_bracket_proc.odin" << 'EOF'
#+verify
package legacy_bracket_proc

f :: proc(x: u32) -> u32 [ #pre x < 10 ] {
	return x + 1
}
EOF
if "$ODIN_BIN" verify "$TMP_DIR/legacy_bracket_proc.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache >/dev/null 2>&1; then
    fail "legacy bracket proc clause block unexpectedly parsed"
fi

cat > "$TMP_DIR/legacy_bracket_struct.odin" << 'EOF'
#+verify
package legacy_bracket_struct

S :: struct {
	x: u32,
} [ #inv x > 0 ]
EOF
if "$ODIN_BIN" verify "$TMP_DIR/legacy_bracket_struct.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache >/dev/null 2>&1; then
    fail "legacy bracket struct clause block unexpectedly parsed"
fi

cat > "$TMP_DIR/legacy_bracket_for.odin" << 'EOF'
#+verify
package legacy_bracket_for

f :: proc(n: u32) {
	for i: u32 = 0; i < n; i += 1 [ #inv i <= n ] {}
}
EOF
if "$ODIN_BIN" verify "$TMP_DIR/legacy_bracket_for.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache >/dev/null 2>&1; then
    fail "legacy bracket for clause block unexpectedly parsed"
fi

cat > "$TMP_DIR/legacy_keywords.odin" << 'EOF'
#+verify
package legacy_keywords

spec f :: proc(x: u32) -> u32 {
	return x
}
EOF
if "$ODIN_BIN" verify "$TMP_DIR/legacy_keywords.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache >/dev/null 2>&1; then
    fail "legacy spec keyword unexpectedly parsed"
fi
pass "legacy_surface_rejected ([...] clause blocks on proc/struct/for, spec/proof/model keywords)"

# Soundness regression: nested pruned struct mutation before uninterpreted @(pure) call must fail
cat > "$TMP_DIR/opaque_nested_neg.odin" << 'EOF'
#+verify
package opaque_nested_neg

Inner :: struct {
	a: u64,
	b: u64,
}

Outer :: struct {
	inner: Inner,
	items: []Inner,
	tag:   u64,
}

@(pure, trusted)
f :: proc(o: Outer) -> u64 {
	return o.inner.a + o.inner.b + o.tag
}

bad_nested_pruned :: proc(o: Outer) {
	x := o
	x.inner.b = 42
	#assert f(x) == f(o)
}

bad_slice_elem_pruned :: proc(o: Outer) where #pre len(o.items) > 0 {
	x := o
	x.items[0].b = 42
	#assert f(x) == f(o)
}
EOF
on_json="$("$ODIN_BIN" verify "$TMP_DIR/opaque_nested_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert d["failed"] == 2, d
procs = {r["proc"] for r in d["results"] if r["status"] == "refuted"}
assert any(p.endswith("bad_nested_pruned") for p in procs), procs
assert any(p.endswith("bad_slice_elem_pruned") for p in procs), procs
' "$on_json" || fail "opaque_nested_neg validation failed: $on_json"
pass "opaque_nested_neg (nested/slice pruned-field mutation rejected for uninterpreted @(pure))"

# Phase B: First-class dependent types (positive verify + erasure build & run)
out="$("$ODIN_BIN" verify "$SCRIPT_DIR/phaseB_pass" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phaseB_pass failed: $out"
"$ODIN_BIN" build "$SCRIPT_DIR/phaseB_pass" -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/phaseB_pass_bin" >/dev/null
"$TMP_DIR/phaseB_pass_bin"
pass "phaseB_pass (dependent aliases, parametric indexed types, dependent structs, containers/slices/ptrs/maps/unions, dependent returns, narrowing, subtyping + erasure)"

# Phase B: Negative soundness tests (all 20 must fail with type-refinement)
pb_neg_json="$("$ODIN_BIN" verify "$SCRIPT_DIR/phaseB_neg" -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert d["unknown"] == 0 and d["errors"] == 0, d
expected_procs = {
    "bad_alias_zero",
    "bad_pow2_three",
    "bad_bit_width",
    "bad_non_empty",
    "bad_index_of",
    "bad_aligned",
    "bad_span_ctor",
    "bad_span_mut_end",
    "bad_span_mut_start",
    "bad_known_bits_ctor",
    "bad_aligned_range_ovf",
    "bad_slice_elem_write",
    "bad_fixed_array_lit",
    "bad_dyn_append",
    "bad_ptr_nil_call",
    "bad_ptr_nullable_call",
    "bad_map_val_write",
    "bad_union_wrap",
    "bad_dep_return",
    "bad_subtyping",
    "bad_zero_init_ptr_non_nil",
    "bad_zero_init_nested_struct",
    "bad_zero_init_fixed_array",
}
refuted = [r for r in d["results"] if r["status"] == "refuted"]
assert len(refuted) >= len(expected_procs), (len(refuted), [(r["proc"], r["kind"]) for r in refuted])
for ep in expected_procs:
    hits = [r for r in refuted if r["proc"].endswith("." + ep) and r["kind"] == "type-refinement"]
    assert hits, (ep, [(r["proc"], r["kind"]) for r in refuted])
' "$pb_neg_json" || fail "phaseB_neg validation failed: $pb_neg_json"
pass "phaseB_neg (23/23 dependent-type soundness negatives refuted)"

# Phase C: Auto-proving engine power (PLE, @(opaque)/#reveal, #trigger, framing, QF_BV bit-blast, readable models)
out="$("$ODIN_BIN" verify "$SCRIPT_DIR/phaseC_pass" -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "phaseC_pass failed: $out"
"$ODIN_BIN" build "$SCRIPT_DIR/phaseC_pass" -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/phaseC_pass_bin" >/dev/null
"$TMP_DIR/phaseC_pass_bin" | grep -q "phaseC_pass OK" || fail "phaseC_pass runtime failed"
pass "phaseC_pass (PLE eval_node induction, @(fuel=N), @(opaque)/#reveal, #trigger, field/slice framing, QF_BV known_bits/MBA + erasure)"

# Phase C: Negative soundness tests & readable Odin counterexample validation
pc_neg_json="$("$ODIN_BIN" verify "$SCRIPT_DIR/phaseC_neg" -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert d["errors"] == 0, d
expected = {
    "bad_known_bits_and": ("refuted", "postcondition"),
    "bad_rec_no_decreases": ("refuted", "assert"),
    "bad_ghost_rec_no_decreases": ("refuted", "termination"),
    "bad_rec_bad_decreases": ("refuted", "termination"),
    "bad_fuel_zero": ("refuted", "assert"),
    "bad_opaque_unrevealed": ("refuted", "assert"),
    "bad_opaque_before_reveal": ("refuted", "assert"),
    "bad_simplify_node": ("non_proved", "postcondition"),
    "bad_mut_field_violation": ("refuted", "postcondition"),
    "bad_slice_mut_caller_stale": ("refuted", "assert"),
    "bad_slice_covariant_mut": ("refuted", "assert"),
    "bad_loop_whole_assign": ("refuted", "postcondition"),
}
non_proved = [r for r in d["results"] if r["status"] != "proved"]
for ep, (want_st, want_kind) in expected.items():
    hits = [r for r in non_proved if r["proc"].endswith("." + ep) and r["kind"] == want_kind]
    assert hits, (ep, [(r["proc"], r["status"], r["kind"]) for r in non_proved])
    if want_st == "refuted":
        assert any(r["status"] == "refuted" and len(r.get("model", [])) > 0 for r in hits), (ep, hits)
kb_hit = [r for r in non_proved if r["proc"].endswith(".bad_known_bits_and")][0]
kb_vals = " ".join(b["value"] for b in kb_hit["model"])
assert "Known_Bits{" in kb_vals and "_" in kb_vals and "0x" in kb_vals, kb_hit["model"]
mf_hit = [r for r in non_proved if r["proc"].endswith(".bad_mut_field_violation")][0]
mf_names = {b["name"] for b in mf_hit["model"]}
assert "r" in mf_names and not any("$is_nil" in n for n in mf_names), mf_hit["model"]
' "$pc_neg_json" || fail "phaseC_neg validation failed: $pc_neg_json"
pass "phaseC_neg (12/12 Phase C soundness negatives refuted + readable Odin counterexamples)"

# Attribute validation & legacy #modifier rejection tests
cat > "$TMP_DIR/attr_bad_fuel_neg.odin" << 'EOF'
#+verify
package attr_bad_fuel_neg
@(pure, fuel=-1)
f :: proc(x: u64) -> u64 { return x }
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/attr_bad_fuel_neg.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "negative fuel unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "between 0 and 32" || fail "negative fuel wrong error: $out"

cat > "$TMP_DIR/attr_bad_fuel_str.odin" << 'EOF'
#+verify
package attr_bad_fuel_str
@(pure, fuel="abc")
f :: proc(x: u64) -> u64 { return x }
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/attr_bad_fuel_str.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "string fuel unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "constant non-negative integer" || fail "string fuel wrong error: $out"

cat > "$TMP_DIR/attr_bad_fuel_missing.odin" << 'EOF'
#+verify
package attr_bad_fuel_missing
@(pure, fuel)
f :: proc(x: u64) -> u64 { return x }
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/attr_bad_fuel_missing.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "missing fuel value unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "requires a constant non-negative integer" || fail "missing fuel wrong error: $out"

cat > "$TMP_DIR/attr_bad_pure_val.odin" << 'EOF'
#+verify
package attr_bad_pure_val
@(pure=1)
f :: proc(x: u64) -> u64 { return x }
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/attr_bad_pure_val.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "@(pure=1) unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "Expected no value for 'pure'" || fail "@(pure=1) wrong error: $out"

cat > "$TMP_DIR/attr_conflict_wrap.odin" << 'EOF'
#+verify
package attr_conflict_wrap
@(wrapping, no_overflow)
f :: proc(x: u64) -> u64 { return x }
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/attr_conflict_wrap.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "@(wrapping, no_overflow) unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "cannot be used together" || fail "@(wrapping, no_overflow) wrong error: $out"

cat > "$TMP_DIR/attr_legacy_where_pure.odin" << 'EOF'
#+verify
package attr_legacy_where_pure
f :: proc(x: u64) -> u64 where #pure { return x }
EOF
if out="$("$ODIN_BIN" verify "$TMP_DIR/attr_legacy_where_pure.odin" -file -verify-z3="$Z3_LIB" -verify-no-cache 2>&1)"; then
    fail "legacy where #pure unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "replaced by declaration attribute" || fail "legacy where #pure wrong error: $out"

cat > "$TMP_DIR/attr_non_verify_pure.odin" << 'EOF'
package attr_non_verify_pure
@(pure)
f :: proc(x: u64) -> u64 { return x }
EOF
if out="$("$ODIN_BIN" check "$TMP_DIR/attr_non_verify_pure.odin" -file -no-entry-point 2>&1)"; then
    fail "@(pure) in non-#+verify file unexpectedly succeeded: $out"
fi
echo "$out" | grep -q "Unknown attribute element name 'pure'" || fail "non-#+verify @(pure) wrong error: $out"

pass "attribute validation & legacy #modifier rejection"

# M0.2: Auto-trigger synthesis for slice/array quantifiers + nested struct/array mutation framing
mkdir -p "$TMP_DIR/m02_smt"
out="$("$ODIN_BIN" verify "$SCRIPT_DIR/m02_pass" -verify-z3="$Z3_LIB" -verify-no-cache -verify-dump-smt="$TMP_DIR/m02_smt" 2>&1)"
echo "$out" | grep -q "0 failed, 0 unknown, 0 errors" || fail "m02_pass failed: $out"
grep -rq ":pattern ((select" "$TMP_DIR/m02_smt" || fail "m02_pass did not synthesize :pattern select triggers"
"$ODIN_BIN" build "$SCRIPT_DIR/m02_pass" -verify -verify-z3="$Z3_LIB" -verify-no-cache -out:"$TMP_DIR/m02_pass_bin" >/dev/null
"$TMP_DIR/m02_pass_bin" | grep -q "m02_pass OK" || fail "m02_pass runtime failed"
pass "m02_pass (slice/multi-array/u32/bool auto-triggers + nested struct/array framing + erasure)"

m02_neg_json="$("$ODIN_BIN" verify "$SCRIPT_DIR/m02_neg" -verify-z3="$Z3_LIB" -verify-no-cache -verify-format=json 2>&1 || true)"
python3 -c '
import json, sys
d = json.loads(sys.argv[1])
assert d["ok"] is False, d
assert d["errors"] == 0, d
expected = [
    "bad_prefix_off_by_one",
    "bad_multi_array_wrong_val",
    "bad_nested_sibling_clobbered",
    "bad_nested_whole_overwrite",
    "bad_nested_slice_rebind",
    "bad_nested_append_len",
]
refuted = [r for r in d["results"] if r["status"] == "refuted"]
for ep in expected:
    hits = [r for r in refuted if r["proc"].endswith("." + ep)]
    assert hits, (ep, [(r["proc"], r["status"], r["kind"]) for r in d["results"] if r["status"] != "proved"])
' "$m02_neg_json" || fail "m02_neg validation failed: $m02_neg_json"
pass "m02_neg (6/6 M0.2 auto-trigger & nested-framing soundness negatives refuted)"

echo "ALL VERIFY TESTS PASSED!"
