package core

// parameterAccess describes the authority needed at the IR boundary, even for
// unused parameters. A snapshot may alias its peer. Exclusive borrows
// cannot, and stable borrows permit no visible writes.
type parameterAccess uint8

const (
	byValue parameterAccess = iota
	stableBorrow
	exclusiveBorrow
	sharedSnapshot
)

// parameterAccesses is the common source of permissions for effect analysis
// and evidence. Indices refer to IR inputs including snapshot projections.
func (p *Program) parameterAccesses() []parameterAccess {
	access := make([]parameterAccess, len(p.Inputs))
	for i, t := range p.Inputs {
		switch {
		case p.HasMemoryPair() && (i == 2 || i == 3), p.HasMemoryTriple() && i >= 3 && i < 6:
			// Identity tokens are values. Aliased snapshots
			// reflect a write through any matching reference.
			access[i] = sharedSnapshot
		case i == 0 && (p.Writable || p.WritableReceiver || p.HasUnwind()):
			access[i] = exclusiveBorrow
		case isSlice(t) || i == 0 && p.ReadOnlyReceiver:
			access[i] = stableBorrow
		}
	}
	return access
}

// Recompute from a validated program. Never accept a summary as input
// evidence. The parameter vector is local to this boundary. The flags
// cover the whole call graph, including calls with discarded results.
type effectSummary struct {
	Parameters                           []parameterAccess
	ReadsMemory, WritesMemory, Allocates bool
	MayPanic, MayExhaust                 bool
	ScalarOnly, SingleScalar             bool
	checkedInt                           bool // local only, representability depends on the adapter
}

func summarizeEffects(p *Program) effectSummary {
	s := effectSummary{
		Parameters: p.parameterAccesses(),
		MayExhaust: p.Step != nil || p.Recursive,
	}
	for _, permission := range s.Parameters {
		s.ReadsMemory = s.ReadsMemory || permission != byValue
		s.WritesMemory = s.WritesMemory || permission == sharedSnapshot || permission == exclusiveBorrow
	}

	// The specialized unwind ABI returns the panic tag as data. Check
	// both entry and step, including operations absent from return values.
	var walk func(*Node)
	walk = func(n *Node) {
		if n == nil {
			return
		}
		if n.Kind == "panic" || p.HasUnwind() && n.Kind == "return" && n.Values[0].Value == "true" {
			s.MayPanic = true
		}
		for _, e := range n.Checks {
			s.MayPanic = s.MayPanic || localCheckMayPanic(p, e)
			switch operationCheck(e) {
			case checkInt:
				s.checkedInt = true
			case checkAlloc, checkExtend:
				s.Allocates = true
			}
		}
		walk(n.Yes)
		walk(n.No)
	}
	walk(p.Entry)
	walk(p.Step)
	s.Allocates = s.Allocates || p.stringAllocation()

	// Legacy slice transformers admit acyclic scalar signatures. M24
	// additionally requires a single scalar throughout each helper body.
	s.ScalarOnly = !s.ReadsMemory && !s.MayExhaust && scalarTypes(p.Inputs) && scalarTypes(p.Results)
	s.SingleScalar = s.ScalarOnly && p.capabilities() == valueIR && len(p.Results) == 1 && len(p.Records) == 0 &&
		!visitExpressions(p, func(e *Expr) bool { return !scalarType(e.Type) })
	// Self calls use selfCallee and are accounted for by Recursive above.
	for _, child := range p.Callees {
		c := summarizeEffects(child)
		s.MayPanic = s.MayPanic || c.MayPanic
		s.MayExhaust = s.MayExhaust || c.MayExhaust
		s.ReadsMemory = s.ReadsMemory || c.ReadsMemory
		s.WritesMemory = s.WritesMemory || c.WritesMemory
		s.Allocates = s.Allocates || c.Allocates
		s.ScalarOnly = s.ScalarOnly && c.ScalarOnly
		s.SingleScalar = s.SingleScalar && c.SingleScalar
	}
	return s
}
