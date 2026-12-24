#+verify
package verify_soundness_neg

Color :: enum u8 {
	Red   = 0,
	Green = 1,
	Blue  = 2,
}

Val :: union {
	i64,
	bool,
}

NonZero :: u64[it != 0]

bad_grows :: proc(s: ^[dynamic]u64) [
	#mut   s,
	#grows s,
] {
	clear(s)
}

write_two :: proc(a, b: ^u64) [
	#mut  a,
	#mut  b,
	#post a^ == 1 && b^ == 2,
] {
	b^ = 2
	a^ = 1
}

bad_alias :: proc() -> u64 {
	x: u64 = 0
	write_two(&x, &x)
	return x
}

bad_index_alias :: proc(arr: []u64, i, j: int) [
	#mut arr,
	#pre 0 <= i && i < len(arr),
	#pre 0 <= j && j < len(arr),
] {
	write_two(&arr[i], &arr[j])
}

Arr_Box :: struct {
	arr: []u64,
}

bad_nested_index_alias :: proc(b: ^Arr_Box, i, j: int) [
	#mut b,
	#pre 0 <= i && i < len(b.arr),
	#pre 0 <= j && j < len(b.arr),
] {
	write_two(&b.arr[i], &b.arr[j])
}

bad_nested_havoc :: proc(b: ^Arr_Box) -> (r: u64) [
	#mut  b,
	#pre  len(b.arr) >= 2,
	#pre  b.arr[0] == 42,
	#post r == 42,
] {
	write_two(&b.arr[0], &b.arr[1])
	return b.arr[0]
}

Inner_U64 :: struct {
	x: u64,
}

Outer_U64 :: struct {
	in1: Inner_U64,
}

bad_nested_field_alias :: proc(o: ^Outer_U64) [
	#mut o,
] {
	write_two(&o.in1.x, &o.in1.x)
}

bad_2d_index_alias :: proc(m: ^[4][4]u64, i, j, k, l: int) [
	#mut m,
	#pre 0 <= i && i < 4 && 0 <= j && j < 4,
	#pre 0 <= k && k < 4 && 0 <= l && l < 4,
] {
	write_two(&m[i][k], &m[j][l])
}

bad_local_ptr_alias :: proc(arr: []u64, i, j: int) [
	#mut arr,
	#pre 0 <= i && i < len(arr),
	#pre 0 <= j && j < len(arr),
] {
	p := &arr[i]
	q := &arr[j]
	write_two(p, q)
}

bad_enum_cast :: proc(x: u8) -> Color {
	return Color(x)
}

bad_union_assert :: proc(u: Val) -> i64 {
	return u.(i64)
}

bad_signed_rem :: proc(a, b: i64) -> i64 [
	#pre b != 0,
] {
	return a % b
}

bad_mut_refined :: proc(p: ^NonZero) [
	#mut p,
] {
	p^ = 0
}

mc_oom_unhandled :: model() [
	#depth  10,
	#states 1000,
	#oom,
] {
	arr: [dynamic]u64
	_, _ = append(&arr, u64(7))
	#assert len(arr) == 1
}
