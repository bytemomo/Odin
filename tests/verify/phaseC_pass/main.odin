#+verify
package phaseC_pass

import "core:fmt"

Known_Bits :: struct {
	known_zeros: u64,
	known_ones:  u64,
} where #inv (it.known_zeros & it.known_ones) == 0

@(pure)
known_bits_and :: proc(a, b: Known_Bits) -> (r: Known_Bits) where
	#post #forall x: u64: #forall y: u64:
		(((x & a.known_ones) == a.known_ones) &&
		 ((~x & a.known_zeros) == a.known_zeros) &&
		 ((y & b.known_ones) == b.known_ones) &&
		 ((~y & b.known_zeros) == b.known_zeros)) =>
		((((x & y) & r.known_ones) == r.known_ones) &&
		 ((~(x & y) & r.known_zeros) == r.known_zeros))
{
	return Known_Bits{
		known_zeros = a.known_zeros | b.known_zeros,
		known_ones  = a.known_ones & b.known_ones,
	}
}

@(pure)
known_bits_or :: proc(a, b: Known_Bits) -> (r: Known_Bits) where
	#post #forall x: u64: #forall y: u64:
		(((x & a.known_ones) == a.known_ones) &&
		 ((~x & a.known_zeros) == a.known_zeros) &&
		 ((y & b.known_ones) == b.known_ones) &&
		 ((~y & b.known_zeros) == b.known_zeros)) =>
		((((x | y) & r.known_ones) == r.known_ones) &&
		 ((~(x | y) & r.known_zeros) == r.known_zeros))
{
	return Known_Bits{
		known_zeros = a.known_zeros & b.known_zeros,
		known_ones  = a.known_ones | b.known_ones,
	}
}

@(pure)
known_bits_xor :: proc(a, b: Known_Bits) -> (r: Known_Bits) where
	#post #forall x: u64: #forall y: u64:
		(((x & a.known_ones) == a.known_ones) &&
		 ((~x & a.known_zeros) == a.known_zeros) &&
		 ((y & b.known_ones) == b.known_ones) &&
		 ((~y & b.known_zeros) == b.known_zeros)) =>
		((((x ~ y) & r.known_ones) == r.known_ones) &&
		 ((~(x ~ y) & r.known_zeros) == r.known_zeros))
{
	return Known_Bits{
		known_zeros = (a.known_zeros & b.known_zeros) | (a.known_ones & b.known_ones),
		known_ones  = (a.known_zeros & b.known_ones) | (a.known_ones & b.known_zeros),
	}
}

@(ghost, wrapping)
mba_add_identity :: proc() where
	#post #forall x: u64: #forall y: u64: (x ~ y) + 2 * (x & y) == x + y
{
}

Node_Kind :: enum u8 {
	Const = 0,
	Var   = 1,
	Xor   = 2,
	Add   = 3,
}

Node :: struct {
	kind: Node_Kind,
	val:  u64,
	lhs:  int,
	rhs:  int,
}

@(ghost, pure, wrapping)
eval_node :: proc(arena: []Node, id: int, env: []u64) -> u64 where
	#pre id >= 0 && id < len(arena),
	#pre #forall k in 0 ..< len(arena):
		(arena[k].kind == .Var => (arena[k].lhs >= 0 && arena[k].lhs < len(env))) &&
		((arena[k].kind == .Xor || arena[k].kind == .Add) =>
			(arena[k].lhs >= 0 && arena[k].lhs < k && arena[k].rhs >= 0 && arena[k].rhs < k)),
	#decreases id
{
	n := arena[id]
	if n.kind == .Const {
		return n.val
	}
	if n.kind == .Var {
		return env[n.lhs]
	}
	if n.kind == .Xor {
		return eval_node(arena, n.lhs, env) ~ eval_node(arena, n.rhs, env)
	}
	return eval_node(arena, n.lhs, env) + eval_node(arena, n.rhs, env)
}

@(wrapping)
simplify_xor_self :: proc(arena: []Node, id: int, env: []u64) -> (res: u64) where
	#pre id >= 0 && id < len(arena),
	#pre #forall k in 0 ..< len(arena):
		(arena[k].kind == .Var => (arena[k].lhs >= 0 && arena[k].lhs < len(env))) &&
		((arena[k].kind == .Xor || arena[k].kind == .Add) =>
			(arena[k].lhs >= 0 && arena[k].lhs < k && arena[k].rhs >= 0 && arena[k].rhs < k)),
	#pre arena[id].kind == .Xor && arena[id].lhs == arena[id].rhs,
	#post res == eval_node(arena, id, env)
{
	return 0
}

@(wrapping)
simplify_add_zero_right :: proc(arena: []Node, id: int, env: []u64) -> (res: int) where
	#pre id >= 0 && id < len(arena),
	#pre #forall k in 0 ..< len(arena):
		(arena[k].kind == .Var => (arena[k].lhs >= 0 && arena[k].lhs < len(env))) &&
		((arena[k].kind == .Xor || arena[k].kind == .Add) =>
			(arena[k].lhs >= 0 && arena[k].lhs < k && arena[k].rhs >= 0 && arena[k].rhs < k)),
	#pre arena[id].kind == .Add && arena[arena[id].rhs].kind == .Const && arena[arena[id].rhs].val == 0,
	#post res >= 0 && res < len(arena),
	#post eval_node(arena, res, env) == eval_node(arena, id, env)
{
	return arena[id].lhs
}

@(pure)
sum_to :: proc(n: u64) -> u64 where
	#pre n <= 10,
	#decreases n
{
	if n == 0 {
		return 0
	}
	return n + sum_to(n - 1)
}

@(pure, fuel=5)
sum_to_deep :: proc(n: u64) -> u64 where
	#pre n <= 10,
	#decreases n
{
	if n == 0 {
		return 0
	}
	return n + sum_to_deep(n - 1)
}

test_ple_fuel :: proc() {
	assert(sum_to(0) == 0)
	assert(sum_to(1) == 1)
	assert(sum_to_deep(4) == 10)
}

@(opaque, pure)
secret_mix :: proc(x: u64) -> u64 where
	#pre x <= 100
{
	return x * 3 + 1
}

test_opaque_congruence :: proc(a, b: u64) where
	#pre a <= 100 && b <= 100 && a == b
{
	assert(secret_mix(a) == secret_mix(b))
}

test_opaque_reveal :: proc() {
	#reveal(secret_mix)
	assert(secret_mix(3) == 10)
}

test_explicit_trigger :: proc(a: []u64, idx: int) where
	#pre len(a) > 0 && idx >= 0 && idx < len(a),
	#pre #forall i in 0 ..< len(a): #trigger(a[i]) :: a[i] >= 10
{
	assert(a[idx] >= 10)
}

test_auto_trigger :: proc(a: []u64, idx: int) where
	#pre len(a) > 0 && idx >= 0 && idx < len(a),
	#pre #forall i in 0 ..< len(a): a[i] <= 255
{
	assert(a[idx] <= 255)
}

Region :: struct {
	base:  u64,
	limit: u64,
	align: u64,
	count: u64,
}

loop_field_frame_ok :: proc(r: ^Region, steps: u64) where
	#mut r,
	#pre r != nil && steps <= 100 && r.count <= 100,
	#post r.base == #old(r.base) && r.limit == #old(r.limit) && r.align == #old(r.align),
	#post r.count == #old(r.count) + steps
{
	i: u64 = 0
	for i < steps where
		#inv i <= steps,
		#inv r.count == #old(r.count) + i,
		#decreases steps - i
	{
		r.count += 1
		i += 1
	}
}

loop_slice_len_frame_ok :: proc(buf: []u64) where
	#mut buf,
	#pre len(buf) <= 16,
	#post len(buf) == #old(len(buf))
{
	i := 0
	for i < len(buf) where
		#inv i >= 0 && i <= len(buf),
		#decreases len(buf) - i
	{
		buf[i] = u64(i)
		i += 1
	}
}

bump_count_only :: proc(r: ^Region) where
	#mut r.count,
	#pre r != nil && r.count < 1000,
	#post r.count == #old(r.count) + 1
{
	r.count += 1
}

caller_field_mut_frame_ok :: proc(r: ^Region) where
	#mut r,
	#pre r != nil && r.base == 0x1000 && r.limit == 0x2000 && r.align == 16 && r.count == 5,
	#post r.base == 0x1000 && r.limit == 0x2000 && r.align == 16 && r.count == 6
{
	bump_count_only(r)
}

main :: proc() {
	kb := known_bits_and(Known_Bits{known_zeros = 0xF0, known_ones = 0x03}, Known_Bits{known_zeros = 0x0C, known_ones = 0x01})
	if kb.known_zeros != 0xFC || kb.known_ones != 0x01 do panic("kb_and")
	kbo := known_bits_or(Known_Bits{known_zeros = 0xF0, known_ones = 0x03}, Known_Bits{known_zeros = 0x30, known_ones = 0x04})
	if kbo.known_zeros != 0x30 || kbo.known_ones != 0x07 do panic("kb_or")
	kbx := known_bits_xor(Known_Bits{known_zeros = 0xF0, known_ones = 0x03}, Known_Bits{known_zeros = 0xF2, known_ones = 0x01})
	if kbx.known_zeros != 0xF1 || kbx.known_ones != 0x02 do panic("kb_xor")

	arena := [3]Node{
		Node{kind = .Var, lhs = 0},
		Node{kind = .Const, val = 0},
		Node{kind = .Add, lhs = 0, rhs = 1},
	}
	env := [1]u64{42}
	simplified := simplify_add_zero_right(arena[:], 2, env[:])
	if simplified < 0 || simplified >= len(arena) do panic("simplify")
	#assert eval_node(arena[:], simplified, env[:]) == 42

	test_ple_fuel()
	test_opaque_congruence(3, 3)
	test_opaque_reveal()

	arr := [3]u64{10, 20, 30}
	test_explicit_trigger(arr[:], 1)
	test_auto_trigger(arr[:], 2)

	reg := Region{base = 0x1000, limit = 0x2000, align = 16, count = 5}
	caller_field_mut_frame_ok(&reg)
	if reg.base != 0x1000 || reg.count != 6 do panic("mut_field")
	loop_field_frame_ok(&reg, 4)
	if reg.base != 0x1000 || reg.limit != 0x2000 || reg.align != 16 || reg.count != 10 do panic("loop_field")
	loop_slice_len_frame_ok(arr[:])
	if len(arr) != 3 do panic("loop_slice")

	fmt.println("phaseC_pass OK")
}
