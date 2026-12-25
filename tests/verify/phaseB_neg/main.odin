#+verify
package phaseB_neg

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

take_nz :: proc(d: Non_Zero_U64) -> u64 { return d }
take_pow2 :: proc(p: Pow2_U64) -> u64 { return p }
take_bw :: proc(w: Bit_Width) -> u16 { return w }
take_ne :: proc(xs: Non_Empty(u8)) -> u8 { return xs[0] }
take_idx :: proc(xs: []u8, i: Index_Of(xs)) -> u8 { return xs[i] }
take_aligned :: proc(a: Pow2_U64, off: Aligned(a)) -> u64 { return off }
read_non_nil :: proc(p: ^u64[it != nil]) -> u64 { return p^ }

bad_alias_zero :: proc() -> u64 {
	return take_nz(0)
}

bad_pow2_three :: proc() -> u64 {
	return take_pow2(3)
}

bad_bit_width :: proc() -> u16 {
	return take_bw(24)
}

bad_non_empty :: proc(xs: []u8) -> u8 {
	return take_ne(xs[0:0])
}

bad_index_of :: proc(xs: []u8) -> u8 {
	return take_idx(xs, len(xs))
}

bad_aligned :: proc() -> u64 {
	return take_aligned(4, 3)
}

bad_span_ctor :: proc() -> Span {
	return Span{start = 10, end = 5}
}

bad_span_mut_end :: proc(s: Span) -> Span where #pre s.start > 0 {
	r := s
	r.end = r.start - 1
	return r
}

bad_span_mut_start :: proc(s: Span) -> Span where #pre s.end < max(u64) {
	r := s
	r.start = r.end + 1
	return r
}

bad_known_bits_ctor :: proc() -> Known_Bits {
	return Known_Bits{known_zeros = 3, known_ones = 2}
}

bad_aligned_range_ovf :: proc() -> Aligned_Slice_Range {
	return Aligned_Slice_Range{align = 8, offset = max(u64) - 7, size = 16}
}

bad_slice_elem_write :: proc(xs: []Non_Zero_U64, i: Index_Of(xs)) {
	xs[i] = 0
}

bad_fixed_array_lit :: proc() -> [2]Non_Zero_U64 {
	return [2]Non_Zero_U64{1, 0}
}

bad_dyn_append :: proc() {
	d := make([dynamic]Non_Zero_U64)
	defer delete(d)
	append(&d, 0)
}

bad_ptr_nil_call :: proc() -> u64 {
	return read_non_nil(nil)
}

bad_ptr_nullable_call :: proc(p: ^u64) -> u64 {
	return read_non_nil(p)
}

bad_map_val_write :: proc(m: ^map[u64]Non_Zero_U64) where #pre m != nil {
	m^[1] = 0
}

bad_union_wrap :: proc() -> Val {
	return Val(u64(0))
}

bad_dep_return :: proc(xs: []u8, n: int[it >= 1 && it <= len(xs)]) -> []u8[len(it) == n] {
	return xs[:n - 1]
}

bad_subtyping :: proc(d: Non_Zero_U64) -> u64 {
	return take_pow2(d)
}

Outer_With_NZ :: struct {
	inner: struct {
		nz: Non_Zero_U64,
	},
}

bad_zero_init_ptr_non_nil :: proc() {
	p: ^u64[it != nil]
	_ = p
}

bad_zero_init_nested_struct :: proc() -> Outer_With_NZ {
	o: Outer_With_NZ
	return o
}

bad_zero_init_fixed_array :: proc() -> [2]Non_Zero_U64 {
	a: [2]Non_Zero_U64
	return a
}
