#+verify
package verify_neg_bugs

overflow_add :: proc(a: u64, b: u64) -> u64 {
	return a + b
}

div_zero :: proc(a: u64, b: u64) -> u64 {
	return a / b
}

shift_oob :: proc(a: u64, s: u64) -> u64 {
	return a << s
}

bad_post :: proc(a: u64) -> (r: u64) where
	#pre  a < 100,
	#post r > 10
{
	return a + 1
}

Pair :: struct {
	lo: u64,
	hi: u64,
} where
	#inv lo < hi

bad_pair :: proc(x: u64) -> Pair {
	return Pair{lo = x, hi = x}
}

slice_oob :: proc(xs: []u64, i: int) -> u64 where
	#pre i >= 0
{
	return xs[i]
}

main :: proc() {}
