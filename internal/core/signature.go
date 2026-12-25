package core

// A role describes the meaning of a position, independently of its type.
// In particular a uintptr value is not necessarily an object identity, and
// the same slice type can be a Go result or an observable write.
type role uint8

const (
	valueRole role = iota
	readSlice
	readMap
	writeSlice
	readReceiver
	writeReceiver
	storageBorrow
	storageOwned
	storageResult
	objectIdentity
	mapIdentity
	objectSnapshot
	mapSnapshot
	unwindCell
	panicTag
	panicPayload
	orderWitness
)

type binding struct {
	semanticType
	role role
}

func (r role) access() parameterAccess {
	switch r {
	case readSlice, readMap, readReceiver, storageBorrow:
		return stableBorrow
	case writeSlice, writeReceiver, unwindCell:
		return exclusiveBorrow
	case objectSnapshot, mapSnapshot:
		return sharedSnapshot
	}
	return byValue
}

// signature is a projection of a validated unit. Keep no parallel graph
// or cached annotations that could go stale after editing or restoring IR.
// Results are [optional panic tag and payload, Go values, post-state].
type signature struct {
	p          *Program
	first, end int // half-open interval of ordinary Go results
	objects    int
}

func (p *Program) signature() signature {
	s := signature{p: p, end: len(p.Results)}
	switch {
	case p.HasUnwind():
		s.first = 2
		s.end--
	case p.hasMemory():
		s.objects = p.MemoryWidth()
	case p.Writable || p.WritableReceiver:
		s.end--
	}
	s.end -= s.objects
	return s
}

func (s signature) input(i int) binding {
	p := s.p
	b := binding{semanticType: p.resolveType(p.Inputs[i])}
	switch {
	case i < s.objects:
		b.role = objectIdentity
		if p.HasMaps() {
			b.role = mapIdentity
		}
	case i < s.argumentStart():
		b.role = objectSnapshot
		if p.HasMaps() {
			b.role = mapSnapshot
		}
	case i == 0 && p.HasUnwind():
		b.role = unwindCell
	case i == 0 && p.WritableReceiver:
		b.role = writeReceiver
	case i == 0 && p.ReadOnlyReceiver:
		b.role = readReceiver
	case i == 0 && p.Writable:
		b.role = writeSlice
	case p.HasStorage():
		b.role = storageBorrow
	case i >= len(p.Inputs)-p.mapWitnesses():
		b.role = orderWitness
	case isSlice(b.id), isList(b.id):
		b.role = readSlice
	case isMap(b.id):
		b.role = readMap
	}
	return b
}

func (s signature) result(i int) binding {
	b := binding{semanticType: s.p.resolveType(s.p.Results[i])}
	switch {
	case i < s.first:
		b.role = panicTag
		if i == 1 {
			b.role = panicPayload
		}
	case i >= s.end:
		// Post-state follows the same order as the corresponding inputs.
		b.role = s.input(s.objects + i - s.end).role
	case s.p.HasStorage():
		b.role = storageResult
	}
	return b
}

func (s signature) slot(i int) binding {
	b := binding{semanticType: s.p.resolveType(s.p.Slots[i])}
	if s.p.HasStorage() {
		b.role = storageBorrow
		if b.id == owned {
			b.role = storageOwned
		}
		return b
	}
	// Only memory loops carry their observable writes in trailing slots.
	if n := len(s.p.Results) - s.end; i >= len(s.p.Slots)-n {
		b.role = s.result(len(s.p.Results) - len(s.p.Slots) + i).role
	}
	return b
}

// Values and post-state share a flat array. Cap the former at the boundary
// so appending to the result tuple cannot overwrite a returned snapshot.
func (s signature) values() []string    { return s.p.Results[s.first:s.end:s.end] }
func (s signature) postState() []string { return s.p.Results[s.end:] }

// Snapshot inputs are ordered as identities, initial snapshots, then
// scalar arguments. The scalar arguments may themselves include uintptr.
func (s signature) argumentStart() int { return 2 * s.objects }

func (s signature) snapshots() []string {
	end := s.argumentStart()
	return s.p.Inputs[s.objects:end:end]
}

func (s signature) arguments() []string { return s.p.Inputs[s.argumentStart():] }

// SnapshotSignature describes a validated memory program. Each root has
// the same snapshot type. The remaining inputs and ordinary results exclude
// identity words and state. Non-memory programs return an empty type.
func (p *Program) SnapshotSignature() (snapshot string, args, results []string) {
	s := p.signature()
	if s.objects == 0 {
		return "", nil, nil
	}
	return s.snapshots()[0], s.arguments(), s.values()
}

// ValueResults separates ordinary results from synthetic receiver or slice
// state on a validated value program. Unmarked results stay values even if
// their type matches the first input. Callers must exclude memory and unwind.
func (p *Program) ValueResults() (values []string, postState string) {
	if !p.Writable && !p.WritableReceiver {
		return p.Results, ""
	}
	s := p.signature()
	return s.values(), s.postState()[0]
}
