package core

import "slices"

const (
	MapOrderKey                   = "map_order"
	MapOrderAssumption            = "The final Boolean input is a synthetic witness selecting which map key to try first. Quantify over both orders for a guarantee about Go. Local allocation succeeds."
	WritableReceiverAssumptionKey = "writable_receiver"
	WritableReceiverAssumption    = "The writable receiver must be non-nil and exclusively accessible for the duration of the call. The result models its final contents."
	ReadOnlyReceiverAssumptionKey = "read_only_receiver"
	ReadOnlyReceiverAssumption    = "The read-only receiver must be non-nil, with stable contents for the duration of the call."
)

// String allocation can fail for lack of resources, outside modeled Go panics.
func (p *Program) stringAllocation() bool {
	return visitExpressions(p, func(e *Expr) bool { return e.Op == "concat" || e.Op == "byte-copy" })
}

// ModelAssumptions identifies abstractions outside the Lean agreement theorem.
// Traverse the selected call graphs because a helper can hide an error result
// or compare a zone sentinel even when its caller returns only a Boolean.
func ModelAssumptions(roots []*Program) map[string]string {
	out := map[string]string{}
	var visit func(*Program)
	visit = func(p *Program) {
		if p.HasStorage() {
			out["storage"] = "Borrowed inputs include capacity tails and remain stable. Origin zero means fresh storage. Growth surplus is implementation dependent. Allocation assumes sufficient resources. Absence denotes a failed check or exhausted loop fuel."
			return
		}
		if p.MapOrder {
			out[MapOrderKey] = MapOrderAssumption
		}
		if p.stringAllocation() {
			out["string_allocation"] = "Intermediate string and byte lengths fit target int. Allocation succeeds. Converted byte slices expose read-only contents."
		}
		if p.HasUnwind() {
			out[UnwindKey] = UnwindAssumption
		}
		if p.HasMemoryTriple() {
			out[MemoryTripleAssumptionKey] = MemoryTripleAssumption
		}
		if p.HasMemoryPair() {
			out[MemoryPairAssumptionKey] = MemoryPairAssumption
		}
		if p.genericLoop() && p.Writable {
			out["slice_write"] = "The caller lends an exclusive writable slice window. Bounds failure retains completed writes."
		} else if !p.Writable && (indexedSliceRead(p) || (p.genericLoop() || p.typedCollections()) && slices.ContainsFunc(p.Inputs, isSlice)) {
			out["slice_read"] = "The visible slice contents must remain stable during the call. Nil and empty slices have the same observations."
		}
		if p.Writable && p.Step == nil && visitExpressions(p, func(e *Expr) bool { return e.Op == "store" }) {
			out["slice_write"] = "The caller lends an exclusive writable slice window. Bounds failure precedes mutation."
		}
		if p.WritableReceiver {
			out[WritableReceiverAssumptionKey] = WritableReceiverAssumption
		}
		if p.ReadOnlyReceiver {
			out[ReadOnlyReceiverAssumptionKey] = ReadOnlyReceiverAssumption
		}
		for _, r := range p.Records {
			for _, f := range r.Fields {
				if f.Type == zoneType {
					out[zoneType] = "unique.Handle equality is token equality. The immutable net/netip sentinels z0, z4, z6noz are 0, 1, 2. Other zones have distinct tokens above 2."
				}
			}
		}
		if slices.Contains(p.Results, errorFlag) {
			out[errorFlag] = "Only nilness is observed. errors.New returns a non-nil error, and integer formatting and error-message concatenation are total."
		}
		for _, child := range p.Callees {
			visit(child)
		}
	}
	for _, p := range roots {
		visit(p)
	}
	return out
}
