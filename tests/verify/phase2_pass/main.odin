#+verify
package phase2_pass

import "base:runtime"
import "core:fmt"

Value_Id :: distinct u32

Mini_Function :: struct {
	values: [dynamic]u64,
}

Valid_Value_Id :: Value_Id(fn: ^Mini_Function) [
	int(it) < len(fn.values),
]

Pair :: struct {
	a: u64,
	b: u64,
}

get_value :: proc(fn: ^Mini_Function, id: Valid_Value_Id(fn)) -> (v: u64) where
	#pure,
	#post v == fn.values[id]
{
	return fn.values[id]
}

add_value :: proc(fn: ^Mini_Function, v: u64) -> (id: Value_Id, ok: bool) where
	#mut fn,
	#grows fn.values,
	#pre len(fn.values) < 1_000_000,
	#post ok => len(fn.values) == #old(len(fn.values)) + 1,
	#post ok => int(id) == #old(len(fn.values)),
	#post ok => int(id) < len(fn.values),
	#post ok => fn.values[id] == v
{
	idx := len(fn.values)
	_, err := append(&fn.values, v)
	if err != nil {
		return 0, false
	}
	return Value_Id(idx), true
}

add_two_and_read_first :: proc(fn: ^Mini_Function, x: u64, y: u64) -> (ok: bool) where
	#mut fn,
	#grows fn.values,
	#pre len(fn.values) < 999_999
{
	id1, ok1 := add_value(fn, x)
	if !ok1 do return false
	id2, ok2 := add_value(fn, y)
	if !ok2 do return false
	v1 := get_value(fn, id1)
	v2 := get_value(fn, id2)
	#assert v1 == x
	#assert v2 == y
	return true
}

append_two :: proc(arr: ^[dynamic]u64, a: u64, b: u64) -> (err: runtime.Allocator_Error) where
	#mut arr,
	#grows arr,
	#pre len(arr) < 1_000_000,
	#post err == nil => len(arr) == #old(len(arr)) + 2,
	#post err == nil => arr^[#old(len(arr))] == a,
	#post err == nil => arr^[#old(len(arr)) + 1] == b
{
	_, err = append(arr, a, b)
	return err
}

ptr_alias_writethrough :: proc(a: u64, b: u64) -> (res: u64) where
	#pre a < 1000 && b < 1000,
	#post res == a + b + 15
{
	x := a
	px := &x
	px^ = x + 5
	#assert x == a + 5
	#assert px^ == a + 5

	p := Pair{a = 0, b = b}
	pp := &p
	pp.a = px^
	pb := &p.b
	pb^ = pb^ + 10
	#assert p.a == a + 5
	#assert p.b == b + 10
	return p.a + p.b
}

ptr_alias_slice_elem :: proc(arr: []u64, idx: int, v: u64) where
	#mut arr,
	#pre 0 <= idx && idx < len(arr),
	#post arr[idx] == v
{
	i := idx
	p := &arr[i]
	i = 0
	p^ = v
	#assert p^ == v
}

ptr_alias_switch_and_loop :: proc(tag: u8, n: int) -> (res: u64) where
	#pre 0 <= n && n <= 10,
	#post res == u64(n) + 1
{
	x: u64 = 0
	p := &x
	switch tag {
	case 0:
		p^ = 1
	case 1:
		p^ = 1
	case:
		p^ = 1
	}
	#assert p^ == 1
	for i := 0; i < n; i += 1 where
		#inv 0 <= i && i <= n,
		#inv x == u64(i) + 1,
		#decreases n - i
{
		p^ = p^ + 1
	}
	return p^
}

poly_clamp_t :: proc($T: typeid, x: T, lo: T, hi: T) -> (r: T) where
	#pure,
	#pre lo <= hi,
	#post r >= lo && r <= hi
{
	if x < lo do return lo
	if x > hi do return hi
	return x
}

poly_max :: proc(a: $T, b: T) -> (r: T) where
	#pure,
	#post r >= a && r >= b && (r == a || r == b)
{
	if a >= b do return a
	return b
}

use_poly :: proc(x: u32, y: i64) -> (u: u32, s: i64) where
	#post u >= 10 && u <= 100,
	#post s >= -50 && s <= 50
{
	u = poly_clamp_t(u32, x, 10, 100)
	m := poly_max(u, u32(20))
	#assert m >= 20
	s = poly_clamp_t(i64, y, -50, 50)
	return u, s
}

main :: proc() where #trusted {
	fn := Mini_Function{}
	defer delete(fn.values)
	ok := add_two_and_read_first(&fn, 11, 22)
	u, s := use_poly(5, 99)
	w := ptr_alias_writethrough(3, 4)
	l := ptr_alias_switch_and_loop(1, 4)
	fmt.printf("phase2_ok=%v u=%d s=%d w=%d l=%d\n", ok, u, s, w, l)
}
