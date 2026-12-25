#+verify
package phaseB_pass

Bit_Width    :: u16[it == 1 || it == 8 || it == 16 || it == 32 || it == 64 || it == 128]
Non_Zero_U64 :: u64[it != 0]
Pow2_U64     :: u64[it != 0 && (it & (it - 1)) == 0]
Non_Empty(T) :: []T[len(it) > 0]
Index_Of(s)  :: int[it >= 0 && it < len(s)]
Aligned(a)   :: u64[a != 0 && (a & (a - 1)) == 0 && (it & (a - 1)) == 0]

Span :: struct {
	start: u64,
	end:   u64[it >= start],
}

Aligned_Slice_Range :: struct {
	align:  Pow2_U64,
	offset: Aligned(align),
	size:   u64[offset + it >= offset],
}

Known_Bits :: struct {
	known_zeros: u64,
	known_ones:  u64[(it & known_zeros) == 0],
}

Val :: union {
	Non_Zero_U64,
	Span,
}

is_even :: proc(x: u64) -> bool where #pure {
	return (x & 1) == 0
}

spans_non_empty_and_ordered :: proc(xs: []Span) -> bool where #pure {
	return len(xs) > 0 && xs[0].start <= xs[0].end
}

known_bits_contains :: proc(kb: Known_Bits, x: u64) -> bool where #pure {
	return (x & kb.known_ones) == kb.known_ones && (~x & kb.known_zeros) == kb.known_zeros
}

known_bits_and :: proc(a, b: Known_Bits) -> (r: Known_Bits[
	#forall x, y: u64 ::
		known_bits_contains(a, x) && known_bits_contains(b, y) =>
		known_bits_contains(r, x & y)
]) {
	return Known_Bits{
		known_zeros = a.known_zeros | b.known_zeros,
		known_ones  = a.known_ones & b.known_ones,
	}
}

div_nz :: proc(n: u64, d: Non_Zero_U64) -> u64 {
	return n / d
}

pass_pow2_as_nz :: proc(n: u64, p: Pow2_U64) -> u64 {
	return div_nz(n, p)
}

bit_width_bytes :: proc(w: Bit_Width) -> u16[it >= 1 && it <= 16] {
	if w == 1 {
		return 1
	}
	return w / 8
}

first_byte :: proc(xs: Non_Empty(u8)) -> u8 {
	return xs[0]
}

first_nz_div :: proc(n: u64, xs: Non_Empty(Non_Zero_U64)) -> u64 {
	return n / xs[0]
}

get_u64_at :: proc(xs: []u64, i: Index_Of(xs)) -> u64 {
	return xs[i]
}

get_u8_at :: proc(xs: []u8, i: Index_Of(xs)) -> u8 {
	return xs[i]
}

slice_take :: proc(xs: []u8, n: int[it >= 0 && it <= len(xs)]) -> []u8[len(it) == n] {
	return xs[:n]
}

use_slice_take :: proc(xs: []u8) -> u8 where #pre len(xs) >= 4 {
	prefix := slice_take(xs, 4)
	return prefix[3]
}

span_len :: proc(s: Span) -> u64 {
	return s.end - s.start
}

span_extend :: proc(s: Span, delta: u64) -> Span where #pre delta <= max(u64) - s.end {
	res := s
	res.end = res.end + delta
	return res
}

range_end :: proc(r: Aligned_Slice_Range) -> u64 {
	#assert (r.offset & (r.align - 1)) == 0
	return r.offset + r.size
}

slice_nz_read_write :: proc(xs: []Non_Zero_U64, i: Index_Of(xs), n: u64) -> u64 {
	q := n / xs[i]
	xs[i] = 7
	return q
}

fixed_array_nz :: proc(a: [4]Non_Zero_U64, n: u64) -> u64 {
	b := [4]Non_Zero_U64{1, 2, 3, 4}
	b[2] = 9
	return (n / a[0]) ~ (n / b[2])
}

dyn_array_nz :: proc(n: u64) -> u64 {
	d := make([dynamic]Non_Zero_U64)
	defer delete(d)
	append(&d, 5)
	if len(d) > 0 {
		return n / d[0]
	}
	return 0
}

slice_whole_vs_elem_pred :: proc(segs: []Span[spans_non_empty_and_ordered(it)], evens: []u64[is_even(it)], i: Index_Of(evens)) -> u64 {
	#assert (evens[i] & 1) == 0
	return segs[0].end - segs[0].start
}

read_non_nil :: proc(p: ^u64[it != nil]) -> u64 {
	return p^
}

call_read_non_nil :: proc(x: u64, maybe_p: ^u64) -> u64 {
	v := x
	a := read_non_nil(&v)
	if maybe_p != nil {
		b := read_non_nil(maybe_p)
		return a | b
	}
	return a
}

map_nz_read_write :: proc(m: ^map[u64]Non_Zero_U64, k: u64, n: u64) -> u64 where #pre m != nil {
	m^[k] = 3
	if v, ok := m^[k]; ok {
		return n / v
	}
	return 0
}

union_narrow :: proc(u: Val, n: u64) -> u64 {
	switch v in u {
	case Non_Zero_U64:
		return n / v
	case Span:
		return v.end - v.start
	}
	return 0
}

union_wrap_ok :: proc(d: Pow2_U64) -> Val {
	return Val(d)
}

branch_and_early_return_narrow :: proc(xs: []u64, idx: int, d: u64) -> u64 {
	if idx < 0 || idx >= len(xs) {
		return 0
	}
	val := get_u64_at(xs, idx)
	if d != 0 {
		return div_nz(val, d)
	}
	return val
}

Err :: enum u8 {
	None = 0,
	Bad  = 1,
}

try_make_nz :: proc(x: u64) -> (v: u64, err: Err) where #post err == .None => v != 0 {
	if x == 0 {
		return 0, .Bad
	}
	return x, .None
}

or_return_narrow :: proc(x: u64, n: u64) -> (q: u64, err: Err) {
	v := try_make_nz(x) or_return
	return div_nz(n, v), .None
}

main :: proc() {
	xs := [4]u64{10, 20, 30, 40}
	_ = get_u64_at(xs[:], 2)
	s := Span{start = 4, end = 12}
	_ = span_len(s)
	r := Aligned_Slice_Range{align = 8, offset = 16, size = 32}
	_ = range_end(r)
	a := Known_Bits{known_zeros = 0b1010, known_ones = 0b0101}
	b := Known_Bits{known_zeros = 0b1100, known_ones = 0b0011}
	_ = known_bits_and(a, b)
	_ = pass_pow2_as_nz(100, 8)
	_ = bit_width_bytes(64)
}
