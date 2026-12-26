#+verify
package m02_neg

Probe_Slot :: struct {
	addr:    u64,
	enabled: bool,
}

Probe_Table :: struct {
	slots:      []Probe_Slot,
	count:      u32,
	generation: u64,
}

Engine_Core :: struct {
	probes: Probe_Table,
	epoch:  u64,
}

Dyn_Holder :: struct {
	items: [dynamic]u64,
	tag:   u32,
}

bad_prefix_off_by_one :: proc(a: []u64) where
	#pre len(a) >= 1,
	#post #forall i in 0 ..< len(a): a[i] == 1
{
	for i in 0 ..< len(a) - 1 where
		#inv 0 <= i && i <= len(a) - 1,
		#inv #forall j in 0 ..< i: a[j] == 1
	{
		a[i] = 1
	}
}

@(wrapping)
bad_multi_array_wrong_val :: proc(dst, src: []u64) where
	#pre len(dst) == len(src) && len(dst) >= 1,
	#post #forall i in 0 ..< len(dst): dst[i] == src[i] + 1
{
	for i in 0 ..< len(dst) where
		#inv 0 <= i && i <= len(dst),
		#inv #forall j in 0 ..< i: dst[j] == src[j] + 2
	{
		dst[i] = src[i] + 2
	}
}

bad_nested_sibling_clobbered :: proc(core: ^Engine_Core) where
	#pre core != nil && len(core.probes.slots) >= 1 && core.probes.count < 100,
	#post core.probes.count == #old(core.probes.count)
{
	for i in 0 ..< len(core.probes.slots) where
		#inv 0 <= i && i <= len(core.probes.slots),
		#inv core.probes.count <= #old(core.probes.count) + u32(i) && core.probes.count < 1000
	{
		core.probes.slots[i] = {addr = 1, enabled = true}
		if core.probes.count < 999 {
			core.probes.count += 1
		}
	}
}

bad_nested_whole_overwrite :: proc(core: ^Engine_Core, fresh: Probe_Table) where
	#pre core != nil && len(core.probes.slots) >= 1,
	#post core.probes.generation == #old(core.probes.generation)
{
	for i in 0 ..< 1 where
		#inv 0 <= i && i <= 1
	{
		core.probes = fresh
	}
}

bad_nested_slice_rebind :: proc(core: ^Engine_Core, other: []Probe_Slot) where
	#pre core != nil,
	#post len(core.probes.slots) == #old(len(core.probes.slots))
{
	for i in 0 ..< 1 where
		#inv 0 <= i && i <= 1
	{
		core.probes.slots = other
	}
}

bad_nested_append_len :: proc(h: ^Dyn_Holder) where
	#pre h != nil && len(h.items) < 100,
	#post len(h.items) == #old(len(h.items))
{
	for i in 0 ..< 1 where
		#inv 0 <= i && i <= 1 && len(h.items) <= 100
	{
		_, _ = append(&h.items, u64(1))
	}
}
