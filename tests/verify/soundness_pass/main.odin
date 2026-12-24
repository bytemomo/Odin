#+verify
package verify_soundness_pass

import "core:slice"

Val :: union {
	i64,
	bool,
}

make_int_val :: proc(x: i64) -> (u: Val) [
	#post u == Val(x),
] {
	u = x
	return u
}

read_val_switch :: proc(u: Val) -> (r: i64) [
	#post #forall x: i64: u == Val(x) => r == x,
] {
	switch v in u {
	case i64:
		return v
	case bool:
		return 1 if v else 0
	}
	return 0
}

checked_unwrap :: proc(u: Val) -> (r: i64) [
	#post #forall x: i64: u == Val(x) => r == x,
] {
	if v, ok := u.(i64); ok {
		return v
	}
	return 0
}

check_floored_mod :: proc() -> (r: i64) [
	#post r == 3,
] {
	a: i64 = -1
	b: i64 = 4
	c: i64 = 1
	d: i64 = -4
	#assert (c %% d) == -3
	return a %% b
}

find_with_break :: proc(s: []u64, target: u64) -> (idx: int) [
	#post 0 <= idx && idx <= len(s),
] {
	i := 0
	for i < len(s) [
		#inv       0 <= i && i <= len(s),
		#decreases len(s) - i,
	] {
		if s[i] == target {
			break
		}
		i += 1
	}
	return i
}

Range :: struct {
	begin: u64,
	end:   u64,
}

Adj_Ranges :: []Range [
	#forall i in 0 ..< len(it): it[i].begin < it[i].end,
	#forall i in 0 ..< len(it) - 1: it[i].end < it[i + 1].begin,
]

check_adj_ranges :: proc(r: Adj_Ranges) -> (ok: bool) [
	#pre  len(r) >= 2,
	#post ok == true,
] {
	return r[0].end < r[1].begin
}

push_one :: proc(s: ^[dynamic]u64, v: u64) [
	#mut   s,
	#grows s,
] {
	_, _ = append(s, v)
}

push_two :: proc(s: ^[dynamic]u64, a, b: u64) -> (n: int, ok: bool) [
	#mut   s,
	#grows s,
	#post  ok => (n == 2 && len(s) == #old(len(s)) + 2 && s[len(s) - 2] == a && s[len(s) - 1] == b),
	#post  !ok => (n == 0 && len(s) == #old(len(s))),
] {
	cnt, err := append(s, a, b)
	return cnt, err == nil
}

write_pair :: proc(a, b: ^u64) [
	#mut  a,
	#mut  b,
	#post a^ == 1 && b^ == 2,
] {
	b^ = 2
	a^ = 1
}

index_alias_disjoint_ok :: proc(arr: []u64, i, j: int) [
	#mut arr,
	#pre 0 <= i && i < len(arr),
	#pre 0 <= j && j < len(arr),
	#pre i != j,
] {
	write_pair(&arr[i], &arr[j])
}

Pair_U64 :: struct {
	first:  u64,
	second: u64,
}

field_alias_disjoint_ok :: proc(p: ^Pair_U64) [
	#mut p,
] {
	write_pair(&p.first, &p.second)
}

Outer_Pair :: struct {
	left:  Pair_U64,
	right: Pair_U64,
}

nested_field_alias_disjoint_ok :: proc(o: ^Outer_Pair) [
	#mut o,
] {
	write_pair(&o.left.first, &o.right.first)
}

Arr_Box :: struct {
	arr: []u64,
}

nested_index_alias_disjoint_ok :: proc(b: ^Arr_Box, i, j: int) [
	#mut b,
	#pre 0 <= i && i < len(b.arr),
	#pre 0 <= j && j < len(b.arr),
	#pre i != j,
] {
	write_pair(&b.arr[i], &b.arr[j])
}

matrix_index_alias_disjoint_ok :: proc(m: ^[4][4]u64, i, j, k, l: int) [
	#mut m,
	#pre 0 <= i && i < 4 && 0 <= j && j < 4,
	#pre 0 <= k && k < 4 && 0 <= l && l < 4,
	#pre i != j || k != l,
] {
	write_pair(&m[i][k], &m[j][l])
}

local_ptr_alias_disjoint_ok :: proc(arr: []u64, i: int) [
	#mut arr,
	#pre len(arr) >= 2,
	#pre 0 <= i && i < len(arr) - 1,
] {
	k := i
	p := &arr[k]
	k += 1
	q := &arr[k]
	write_pair(p, q)
}

mc_partial_slice_sort :: model() [
	#depth  32,
	#states 1000,
] {
	arr: [dynamic]u64
	_, _ = append(&arr, u64(10), u64(3), u64(1))
	slice.sort(arr[1:3])
	#assert arr[0] == 10
	#assert arr[1] == 1
	#assert arr[2] == 3
}

inc_safe :: proc(p: ^u64) [
	#mut  p,
	#pre  p^ < max(u64),
	#post p^ == #old(p^) + 1,
] {
	p^ += 1
}

double_bounded :: proc(x: u64) -> (r: u64) [
	#pre  x <= 100,
	#post r == x + x,
] {
	return x + x
}

mc_mut_rename_and_pre :: model(start: u64) [
	#depth  16,
	#states 2000,
	#pre    start < 3,
] {
	counter := start
	inc_safe(&counter)
	#assert counter == start + 1
	arr: [dynamic]u64
	_, err := append(&arr, counter)
	if err == nil {
		#assert len(arr) == 1
	}
}

bmc_proc_contract :: model(x: u64) [
	#bmc,
	#unwind 4,
	#pre    x <= 10,
] {
	y := double_bounded(x)
	#assert y == x + x
}

main :: proc() {
	u := make_int_val(42)
	if checked_unwrap(u) != 42 do panic("checked_unwrap failed")
	if read_val_switch(u) != 42 do panic("read_val_switch failed")
	if check_floored_mod() != 3 do panic("check_floored_mod failed")
}
