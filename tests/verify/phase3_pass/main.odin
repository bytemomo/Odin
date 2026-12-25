#+verify
package phase3_pass

import "core:fmt"
import "core:slice"

Range :: struct {
	begin: u64,
	end:   u64,
}

map_insert_lookup_delete :: proc(k1: u64, k2: u64, v1: u32, v2: u32) -> (ok: bool) where
	#pre k1 != k2,
	#post ok
{
	m := make(map[u64]u32)
	#assert len(m) == 0
	#assert k1 not_in m

	m[k1] = v1
	#assert len(m) == 1
	#assert k1 in m
	#assert m[k1] == v1

	m[k1] = v2
	#assert len(m) == 1
	#assert m[k1] == v2

	m[k2] = v1
	#assert len(m) == 2
	got, found := m[k2]
	#assert found && got == v1
	#assert m[k1] == v2

	delete_key(&m, k1)
	#assert len(m) == 1
	#assert k1 not_in m
	#assert k2 in m && m[k2] == v1

	clear(&m)
	#assert len(m) == 0
	#assert k2 not_in m
	return true
}

map_mut_insert :: proc(m: ^map[u64]u32, k: u64, v: u32) where
	#mut m,
	#pre k not_in m^,
	#pre len(m^) < 1_000_000,
	#post k in m^,
	#post m^[k] == v,
	#post len(m^) == #old(len(m^)) + 1,
	#post #forall other: u64: other != k => ((other in m^) == (other in #old(m^)) && m^[other] == #old(m^)[other])
{
	m^[k] = v
}

map_call_framing :: proc(m: ^map[u64]u32, k1: u64, k2: u64, v1: u32, v2: u32) where
	#mut m,
	#pre k1 != k2,
	#pre k1 not_in m^ && k2 not_in m^,
	#pre len(m^) < 999_999,
	#post k1 in m^ && m^[k1] == v1,
	#post k2 in m^ && m^[k2] == v2,
	#post len(m^) == #old(len(m^)) + 2
{
	map_mut_insert(m, k1, v1)
	map_mut_insert(m, k2, v2)
}

sort_ints_post :: proc(s: []u64) where
	#mut s,
	#post len(s) == #old(len(s)),
	#post #forall i in 0 ..< len(s): #forall j in 0 ..< len(s): i < j => s[i] <= s[j]
{
	slice.sort(s)
}

sort_ranges_preserves_elem_prop :: proc(ranges: []Range) where
	#mut ranges,
	#pre  #forall i in 0 ..< len(ranges): ranges[i].begin < ranges[i].end,
	#post len(ranges) == #old(len(ranges)),
	#post #forall i in 0 ..< len(ranges): ranges[i].begin < ranges[i].end,
	#post #forall i in 0 ..< len(ranges): #forall j in 0 ..< len(ranges): i < j => ranges[i].begin <= ranges[j].begin
{
	slice.sort_by(ranges, proc(a, b: Range) -> bool { return a.begin < b.begin })
}

main :: proc() where #trusted {
	ok := map_insert_lookup_delete(10, 20, 111, 222)
	arr := [3]u64{30, 10, 20}
	sort_ints_post(arr[:])
	fmt.printf("phase3_ok=%v sorted=%v\n", ok, arr)
}
