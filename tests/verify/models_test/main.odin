#+verify
package verify_models

Item :: struct {
	val: u8,
}

mc_pass :: model() [
	#depth  8,
	#states 10_000,
] {
	x := #any(u8)
	if x < 10 {
		y := x + 1
		#assert y > x
		#assert y <= 10
	}
}

mc_fail :: model() [
	#depth  8,
	#states 10_000,
] {
	x := #any(u8)
	if x < 10 {
		#assert x != 5
	}
}

bmc_pass :: model(a: u64, b: u64) [
	#bmc,
	#unwind 4,
	#pre    a <= 100 && b <= 100,
] {
	s := a + b
	#assert s <= 200
	#assert s >= a
}

bmc_fail :: model(a: u64) [
	#bmc,
	#unwind 4,
	#pre    a <= 10,
] {
	#assert a != 7
}

main :: proc() {}
