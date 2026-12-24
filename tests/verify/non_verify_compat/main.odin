package verify_non_verify_compat

spec :: proc(x: int) -> int {
	return x + 1
}

proof :: proc(it: int) -> int {
	return it * 2
}

model :: proc(a: int) -> int {
	it := a + 3
	return it
}

main :: proc() {
	s := spec(10)
	p := proof(s)
	m := model(p)
	if m != 25 {
		panic("unexpected result")
	}
}
