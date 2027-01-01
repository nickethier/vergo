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
		Parameters: make([]parameterAccess, len(p.Inputs)),
		MayExhaust: p.Step != nil || p.Recursive,
	}
	sig := p.signature()
	for i := range p.Inputs {
		permission := sig.input(i).role.access()
		s.Parameters[i] = permission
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
		if n.Kind == "panic" || n.Kind == "nilFault" || p.HasUnwind() && n.Kind == "return" && n.Values[0].Value == "true" {
			s.MayPanic = true
		}
		for _, e := range n.Checks {
			op := p.operation(e)
			s.MayPanic = s.MayPanic || op.localCheckMayPanic()
			switch op.check {
			case checkInt:
				s.checkedInt = true
			case checkAlloc, checkExtend, checkMake, checkAppend:
				s.Allocates = true
			}
		}
		walk(n.Yes)
		walk(n.No)
	}
	walk(p.Entry)
	walk(p.Step)
	for _, block := range p.Blocks {
		walk(block.Body)
	}
	s.Allocates = s.Allocates || p.stringAllocation() || p.buildsSlices()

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

// TotalScalarHelper reports whether a validated program and all of its
// callees satisfy the composition checker’s single-result scalar effect
// restriction. Callers still need to check model assumptions and supported
// operations for their particular backend.
func (p *Program) TotalScalarHelper() bool {
	return summarizeEffects(p).totalScalarHelper()
}
