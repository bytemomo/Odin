#+verify
package verify_advanced_pass

import "base:intrinsics"

Status :: enum u8 {
	Ok  = 0,
	Err = 1,
}

Interval :: struct {
	lo: u64,
	hi: u64,
} where
	#inv lo < hi

Sorted_Intervals :: []Interval [
	#forall i in 0 ..< len(it): #forall j in 0 ..< len(it): i < j => it[i].hi < it[j].lo,
]

bump_mut :: proc(p: ^u64) where
	#mut  p,
	#pre  p^ < max(u64),
	#post p^ == #old(p^) + 1
{
	p^ += 1
}

@(pure)
clz_non_zero_u128 :: proc(x: u128) -> (n: uint) where
	#pre  x != 0,
	#post n <= 127
{
	return uint(intrinsics.count_leading_zeros(x))
}

ghost_tracking :: proc(x: u64) -> (r: u64) where
	#pre  x < 1000,
	#post r == x + 2
{
	@(ghost) start := x
	y := x + 1
	#assert y == start + 1
	return y + 1
}

@(trusted)
trusted_oracle :: proc(x: u64) -> (r: u64) where
	#post r == x
{
	return x
}

use_trusted :: proc(x: u64) -> (r: u64) where
	#pre  x < 100,
	#post r == x + 1
{
	v := trusted_oracle(x)
	return v + 1
}

find_interval :: proc(xs: Sorted_Intervals, target: u64) -> (idx: int) where
	#post 0 <= idx && idx <= len(xs),
	#post #forall i in 0 ..< idx: xs[i].hi <= target,
	#post idx < len(xs) => xs[idx].hi > target
{
	low, high := 0, len(xs)
	for low < high where
		#inv       0 <= low && low <= high && high <= len(xs),
		#inv       #forall i in 0 ..< low: xs[i].hi <= target,
		#inv       high < len(xs) => xs[high].hi > target,
		#decreases high - low
{
		mid := low + (high - low) / 2
		if xs[mid].hi <= target do low = mid + 1
		else do high = mid
	}
	return low
}

main :: proc() {
	v: u64 = 10
	bump_mut(&v)
	if v != 11 do panic("bump_mut failed")
	if ghost_tracking(5) != 7 do panic("ghost_tracking failed")
	if use_trusted(41) != 42 do panic("use_trusted failed")
}
