#+verify
package verify_cache_test

helper :: proc(x: u64) -> (r: u64) where
	#pre  x < 100,
	#post r >= x && r <= x + 10
{
	return x + 1
}

caller :: proc(a: u64) -> (y: u64) where
	#pre  a < 50,
	#post y >= a && y <= 60
{
	return helper(a)
}

main :: proc() {}
