package core

import (
	"fmt"
	"slices"
	"strings"
)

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

// Use qualified instances, not root positions, so reversing a batch yields
// the same evidence. Callee indices distinguish different captured environments.
func assumptionName(p *Program) string {
	name := p.Package + "." + p.Function
	if len(p.TypeArgs) != 0 {
		name += "[" + strings.Join(p.TypeArgs, ",") + "]"
	}
	return name
}

// Keep the aggregate slice keys for existing readers. Failure visibility
// belongs to the individual window, never to all writers in a batch.
func (p *Program) accessAssumptions(out map[string]string, path string) {
	sig := p.signature()
	for i := range p.Inputs {
		r := sig.input(i).role
		var rule string
		switch r.access() {
		case stableBorrow:
			rule = "stable read"
			if r == readSlice {
				out["slice_read"] = "Stable slice reads require unchanged visible contents during that call. Nil and empty slices have the same observations."
			}
		case exclusiveBorrow:
			rule = "exclusive access"
			if r == writeSlice {
				out["slice_write"] = "The caller lends an exclusive writable slice window."
				switch {
				case p.genericLoop():
					rule += ". Bounds failure retains completed writes"
				case p.Step == nil && visitExpressions(p, func(e *Expr) bool { return e.Op == "store" }):
					rule += ". Bounds failure precedes mutation"
				}
			}
		case sharedSnapshot:
			rule = "shared snapshot"
		default:
			continue
		}
		out[fmt.Sprintf("access.%s.arg%06d", path, i)] = fmt.Sprintf("%s arg%d requires %s.", path, i, rule)
	}
}

func (p *Program) erasedAssumptions(out map[string]string, path string) {
	if p.Erased&erasedItoa != 0 {
		out["erased."+path+".strconv.Itoa"] = path + " assumes strconv.Itoa is total."
	}
	if p.Erased&erasedNew != 0 {
		out["erased."+path+".errors.New"] = path + " assumes errors.New returns a non-nil error."
	}
	if p.Erased&erasedConcat != 0 {
		out["erased."+path+".concat"] = path + " assumes discarded message concatenation is total."
	}
}

// ModelAssumptions identifies abstractions outside the Lean agreement theorem.
// Traverse the selected call graphs because a helper can hide an error result
// or compare a zone sentinel even when its caller returns only a Boolean.
func ModelAssumptions(roots []*Program) map[string]string {
	out := map[string]string{}
	var visit func(*Program, string)
	visit = func(p *Program, path string) {
		p.accessAssumptions(out, path)
		p.erasedAssumptions(out, path)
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
		if p.memoryRoots() > 0 {
			out[MemoryRootsAssumptionKey] = MemoryRootsAssumption
		}
		if p.HasMemoryTriple() {
			out[MemoryTripleAssumptionKey] = MemoryTripleAssumption
		}
		if p.HasMemoryPair() {
			out[MemoryPairAssumptionKey] = MemoryPairAssumption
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
		for i, child := range p.Callees {
			visit(child, fmt.Sprintf("%s/%s/%s", path, CalleeNamespace(i), assumptionName(child)))
		}
	}
	for _, p := range roots {
		visit(p, assumptionName(p))
	}
	return out
}
