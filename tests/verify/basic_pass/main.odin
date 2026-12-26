#+verify
package verify_basic_pass

Non_Zero_U64 :: u64[it != 0]

Pair :: struct {
	lo: u64,
	hi: u64,
} where
	#inv lo < hi

safe_div :: proc(a: u64, b: Non_Zero_U64) -> (q: u64) where
	#post q <= a
{
	return a / b
}

checked_add_u64 :: proc(a: u64, b: u64) -> (sum: u64, ok: bool) where
	#post ok == (#int(a) + #int(b) <= max(u64)),
	#post ok => sum == a + b
{
	if a > max(u64) - b {
		return 0, false
	}
	return a + b, true
}

@(wrapping)
wrapping_add_u64 :: proc(a: u64, b: u64) -> (r: u64) where
	#post r == a + b
{
	return a + b
}

pair_span :: proc(p: Pair) -> (span: u64) where
	#post span > 0,
	#post span == p.hi - p.lo
{
	return p.hi - p.lo
}

@(ghost, pure)
is_even :: proc(x: u64) -> bool {
	return (x & 1) == 0
}

@(ghost)
xor_self_zero :: proc(x: u64) where
	#post (x ~ x) == 0
{}

@(ghost)
double_is_even :: proc(x: u64) where
	#pre  x <= max(u64) / 2,
	#post is_even(x + x)
{}

sum_upto :: proc(n: u64) -> (acc: u64) where
	#pre  n <= 1000,
	#post acc == n
{
	i: u64 = 0
	for i < n where
		#inv       i <= n,
		#decreases n - i
{
		i += 1
	}
	return i
}

main :: proc() {}
