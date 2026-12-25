#+verify
package phaseC_neg

Known_Bits :: struct {
	known_zeros: u64,
	known_ones:  u64,
} where #inv (it.known_zeros & it.known_ones) == 0

Non_Zero_U64 :: u64[it != 0]
Pow2_U64 :: u64[it != 0 && (it & (it - 1)) == 0]

bad_known_bits_and :: proc(a, b: Known_Bits) -> (r: Known_Bits) where
	#post #forall x: u64: #forall y: u64:
		(((x & a.known_ones) == a.known_ones) &&
		 ((~x & a.known_zeros) == a.known_zeros) &&
		 ((y & b.known_ones) == b.known_ones) &&
		 ((~y & b.known_zeros) == b.known_zeros)) =>
		((((x & y) & r.known_ones) == r.known_ones) &&
		 ((~(x & y) & r.known_zeros) == r.known_zeros))
{
	return Known_Bits{
		known_zeros = a.known_zeros & b.known_zeros,
		known_ones  = a.known_ones | b.known_ones,
	}
}

rec_no_decreases :: #pure proc(n: u64) -> u64 where
	#wrapping
{
	if n == 0 {
		return 0
	}
	return 1 + rec_no_decreases(n - 1)
}

bad_rec_no_decreases :: proc() {
	assert(rec_no_decreases(1) == 1)
}

bad_ghost_rec_no_decreases :: #ghost #pure proc(n: u64) -> u64 where
	#wrapping
{
	if n == 0 {
		return 0
	}
	return 1 + bad_ghost_rec_no_decreases(n - 1)
}

bad_rec_bad_decreases :: #pure proc(n: u64) -> u64 where
	#wrapping,
	#decreases n
{
	if n == 0 {
		return 0
	}
	return 1 + bad_rec_bad_decreases(n)
}

sum_zero_fuel :: #pure proc(n: u64) -> u64 where
	#wrapping,
	#pre n <= 10,
	#decreases n,
	#fuel(0)
{
	if n == 0 {
		return 0
	}
	return n + sum_zero_fuel(n - 1)
}

bad_fuel_zero :: proc() {
	assert(sum_zero_fuel(1) == 1)
}

secret_hidden :: #opaque #pure proc(x: u64) -> u64 where
	#pre x <= 100
{
	return x * 3 + 1
}

bad_opaque_unrevealed :: proc() {
	assert(secret_hidden(3) == 10)
}

bad_opaque_before_reveal :: proc() {
	assert(secret_hidden(3) == 10)
	#reveal(secret_hidden)
}

Node_Kind :: enum u8 {
	Const = 0,
	Add   = 1,
}

Node :: struct {
	kind: Node_Kind,
	val:  u64,
	lhs:  int,
	rhs:  int,
}

eval_node :: #ghost #pure proc(arena: []Node, id: int) -> u64 where
	#wrapping,
	#pre id >= 0 && id < len(arena),
	#pre #forall k in 0 ..< len(arena):
		(arena[k].kind == .Add => (arena[k].lhs >= 0 && arena[k].lhs < k && arena[k].rhs >= 0 && arena[k].rhs < k)),
	#decreases id
{
	n := arena[id]
	if n.kind == .Const {
		return n.val
	}
	return eval_node(arena, n.lhs) + eval_node(arena, n.rhs)
}

bad_simplify_node :: proc(arena: []Node, id: int) -> (res: int) where
	#wrapping,
	#pre len(arena) == 2 && id == 1,
	#pre arena[0].kind == .Const && arena[1].kind == .Add && arena[1].lhs == 0 && arena[1].rhs == 0,
	#pre arena[0].val == 1,
	#post res >= 0 && res < len(arena),
	#post eval_node(arena, res) == eval_node(arena, id)
{
	return arena[id].lhs
}

Region :: struct {
	base:  u64,
	count: u64,
}

bad_mut_field_violation :: proc(r: ^Region) where
	#mut r.count,
	#pre r != nil && r.count < 100
{
	r.count += 1
	r.base = 999
}

corrupt_slice :: proc(xs: []Non_Zero_U64) where
	#pre len(xs) > 0
{
	xs[0] = 3
}

bad_slice_mut_caller_stale :: proc(xs: []Non_Zero_U64) where
	#pre len(xs) > 0 && xs[0] == 4
{
	corrupt_slice(xs)
	assert(xs[0] == 4)
}

bad_slice_covariant_mut :: proc(xs: []Pow2_U64) where
	#pre len(xs) > 0 && xs[0] == 4
{
	corrupt_slice(xs)
	assert((xs[0] & (xs[0] - 1)) == 0)
}

bad_loop_whole_assign :: proc(r: ^Region) where
	#mut r,
	#pre r != nil && r.base == 42,
	#post r.base == 42
{
	i: u64 = 0
	for i < 2 where
		#inv i <= 2,
		#decreases 2 - i
	{
		r^ = Region{base = i, count = i}
		i += 1
	}
}
