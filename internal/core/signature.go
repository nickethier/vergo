package core

// splitResults separates the ordinary result tuple from the post-state of
// a validated slice writer or receiver method. The flat IR and Lean ABI
// keep the latter last. An unmarked result stays a value even if its type
// matches the first input (including legacy scalar helpers lowered by value).
func (p *Program) splitResults() (values []string, postState string) {
	if !p.Writable && !p.WritableReceiver {
		return p.Results, ""
	}
	n := p.signature().end
	return p.Results[:n:n], p.Results[n]
}

// A role describes the meaning of a position, independently of its type.
// In particular a uintptr value is not necessarily an object identity, and
// the same slice type can be a Go result or an observable write.
type role uint8

const (
	valueRole role = iota
	readSlice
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
	case readSlice, readReceiver, storageBorrow:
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
	case p.HasMemoryPair():
		s.objects = 2
	case p.HasMemoryTriple():
		s.objects = 3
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
	case i < 2*s.objects:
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
	case p.MapOrder && i == len(p.Inputs)-1:
		b.role = orderWitness
	case isSlice(b.id):
		b.role = readSlice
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

// ValueResults separates ordinary results from synthetic receiver or
// slice state on a validated value program. Callers must exclude special
// memory and unwind ABIs before using this projection.
func (p *Program) ValueResults() ([]string, string) { return p.splitResults() }
