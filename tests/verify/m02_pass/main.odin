#+verify
package m02_pass

import "core:fmt"

Probe_Slot :: struct {
	addr:    u64,
	tag:     u32,
	enabled: bool,
}

Probe_Table :: struct {
	slots:      []Probe_Slot,
	shadow:     []u64,
	count:      u32,
	generation: u64,
}

Engine_Core :: struct {
	probes:   Probe_Table,
	regs:     [16]u64,
	mem_tags: []u8,
	flags:    u64,
	epoch:    u64,
	active:   bool,
}

@(pure)
slot_is_valid :: proc(s: Probe_Slot) -> bool {
	return s.enabled && s.addr != 0
}

fill_valid_slots :: proc(slots: []Probe_Slot, addr: u64) where
	#pre addr != 0,
	#post #forall i in 0 ..< len(slots): slot_is_valid(slots[i])
{
	for i in 0 ..< len(slots) where
		#inv 0 <= i && i <= len(slots),
		#inv #forall j in 0 ..< i: slot_is_valid(slots[j])
	{
		slots[i] = {addr = addr, tag = 1, enabled = true}
	}
}

@(wrapping)
copy_add_multi_array :: proc(dst, src: []u64, delta: u64) where
	#pre len(dst) == len(src),
	#post #forall i in 0 ..< len(dst): dst[i] == src[i] + delta
{
	for i in 0 ..< len(dst) where
		#inv 0 <= i && i <= len(dst),
		#inv #forall j in 0 ..< i: dst[j] == src[j] + delta
	{
		dst[i] = src[i] + delta
	}
}

zip_xor_three_arrays :: proc(a, b, out: []u32) where
	#pre len(a) == len(out) && len(b) == len(out),
	#post #forall i in 0 ..< len(out): out[i] == (a[i] ~ b[i])
{
	for i in 0 ..< len(out) where
		#inv 0 <= i && i <= len(out),
		#inv #forall j in 0 ..< i: out[j] == (a[j] ~ b[j])
	{
		out[i] = a[i] ~ b[i]
	}
}

mark_bool_flags_u32 :: proc(flags: []bool, n: u32) where
	#pre int(n) <= len(flags),
	#post #forall i in u32(0) ..< n: flags[i]
{
	for i := u32(0); i < n; i += 1 where
		#inv i <= n,
		#inv #forall j in u32(0) ..< i: flags[j]
	{
		flags[i] = true
	}
}

update_single_probe_slot :: proc(core: ^Engine_Core, idx: int, addr: u64) where
	#pre core != nil,
	#pre 0 <= idx && idx < len(core.probes.slots),
	#pre addr != 0,
	#pre #forall r in 0 ..< 16: core.regs[r] != 0,
	#post len(core.probes.slots) == #old(len(core.probes.slots)),
	#post slot_is_valid(core.probes.slots[idx]),
	#post core.probes.slots[idx].addr == addr,
	#post #forall j in 0 ..< len(core.probes.slots): j != idx => core.probes.slots[j] == #old(core.probes.slots[j]),
	#post core.probes.count == #old(core.probes.count),
	#post core.probes.generation == #old(core.probes.generation),
	#post len(core.probes.shadow) == #old(len(core.probes.shadow)),
	#post #forall j in 0 ..< len(core.probes.shadow): core.probes.shadow[j] == #old(core.probes.shadow[j]),
	#post core.epoch == #old(core.epoch) && core.flags == #old(core.flags) && core.active == #old(core.active),
	#post #forall r in 0 ..< 16: core.regs[r] == #old(core.regs[r]) && core.regs[r] != 0,
	#post #forall k in 0 ..< len(core.mem_tags): core.mem_tags[k] == #old(core.mem_tags[k])
{
	core.probes.slots[idx] = {addr = addr, tag = 7, enabled = true}
}

init_probe_slots_loop :: proc(core: ^Engine_Core, base_addr: u64) where
	#pre core != nil,
	#pre base_addr != 0,
	#pre #forall r in 0 ..< 16: core.regs[r] == 0x55,
	#post len(core.probes.slots) == #old(len(core.probes.slots)),
	#post #forall i in 0 ..< len(core.probes.slots): slot_is_valid(core.probes.slots[i]),
	#post core.probes.count == #old(core.probes.count),
	#post core.probes.generation == #old(core.probes.generation),
	#post #forall j in 0 ..< len(core.probes.shadow): core.probes.shadow[j] == #old(core.probes.shadow[j]),
	#post core.epoch == #old(core.epoch),
	#post #forall r in 0 ..< 16: core.regs[r] == 0x55
{
	for i in 0 ..< len(core.probes.slots) where
		#inv 0 <= i && i <= len(core.probes.slots),
		#inv #forall j in 0 ..< i: slot_is_valid(core.probes.slots[j])
	{
		core.probes.slots[i] = {addr = base_addr, tag = 2, enabled = true}
	}
}

main :: proc() {
	slots := [4]Probe_Slot{}
	shadow := [2]u64{11, 22}
	tags := [2]u8{3, 4}
	core := Engine_Core{
		probes = Probe_Table{
			slots = slots[:],
			shadow = shadow[:],
			count = 4,
			generation = 9,
		},
		mem_tags = tags[:],
		flags = 1,
		epoch = 77,
		active = true,
	}
	for r in 0 ..< 16 where
		#inv 0 <= r && r <= 16,
		#inv #forall k in 0 ..< r: core.regs[k] == 0x55
	{
		core.regs[r] = 0x55
	}
	init_probe_slots_loop(&core, 0x1000)
	update_single_probe_slot(&core, 2, 0x2000)
	if core.probes.slots[2].addr != 0x2000 || core.epoch != 77 || core.probes.count != 4 {
		panic("m02_pass mismatch")
	}
	fmt.println("m02_pass OK")
}
