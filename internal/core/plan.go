package core

import (
	"fmt"
	"reflect"
	"slices"
	"strconv"
	"strings"
)

// RenderInterface describes the emitted function and its modeled Go domain.
type RenderInterface struct {
	// Guards contains the executable Lean predicates for legacy index and
	// storage checks, local to this function. They may be path conditional.
	Guards            []string          `json:"guards,omitempty"`
	InlinedStorage    string            `json:"inlined_storage,omitempty"`
	InlinedLoop       string            `json:"inlined_loop,omitempty"` // origin of a forwarded loop and its type arguments
	TypeArgs          []string          `json:"type_args,omitempty"`
	MapOrder          bool              `json:"map_order,omitempty"`
	MapTraversals     int               `json:"map_traversals,omitempty"`
	MapKeys           int               `json:"map_keys,omitempty"`
	MemoryRoots       int               `json:"memory_roots,omitempty"`
	MemoryTriple      bool              `json:"memory_triple,omitempty"`
	MemoryPair        bool              `json:"memory_pair,omitempty"`
	WritableReceiver  bool              `json:"writable_receiver,omitempty"`
	ReadOnlyReceiver  bool              `json:"read_only_receiver,omitempty"`
	Function          string            `json:"function"`
	Declaration       string            `json:"declaration"`
	Binders           []RenderBinder    `json:"binders"`
	Results           []RenderValue     `json:"results"`
	NewResults        []int             `json:"new_results,omitempty"`        // results that are pointers to new structs
	NilResults        []int             `json:"nil_results,omitempty"`        // those that can be nil with an error
	ReturnsReceiver   bool              `json:"returns_receiver,omitempty"`   // the Go result is the receiver, so Results leaves it out
	PointerValues     bool              `json:"pointer_values,omitempty"`     // pointers to structs are nil flags with contents
	LinkedValues      bool              `json:"linked_values,omitempty"`      // some of them lead to lists or trees
	InterfaceValues   bool              `json:"interface_values,omitempty"`   // interfaces are Kinds with contents
	SealedInterfaces  bool              `json:"sealed_interfaces,omitempty"`  // some of them can hold no other type
	UnknownCalls      []string          `json:"unknown_calls,omitempty"`      // calls to code from outside, in the function itself
	NonNilInputs      bool              `json:"non_nil_inputs,omitempty"`     // the model leaves out inputs with a nil interface or function
	TrustedInterfaces bool              `json:"trusted_interfaces,omitempty"` // for some of them this is an assumption
	FreeLocks         bool              `json:"free_locks,omitempty"`         // the code takes locks
	ErrorValues       bool              `json:"error_values,omitempty"`       // errors are Kinds with answers
	ComparableErrors  bool              `json:"comparable_errors,omitempty"`
	ErrorTexts        bool              `json:"error_texts,omitempty"` // errors have messages
	NilLists          bool              `json:"nil_lists,omitempty"`   // some lists and maps say whether they are nil
	Slots             []RenderValue     `json:"slots,omitempty"`
	LeanResult        string            `json:"lean_result"`
	Adapter           string            `json:"adapter"`
	Bits              int               `json:"bits"`
	MayPanic          bool              `json:"may_panic"`
	MayExhaust        bool              `json:"may_exhaust"`
	MayReject         bool              `json:"may_reject"`
	Writable          bool              `json:"writable"`
	Callees           []RenderInterface `json:"callees,omitempty"`
}

type RenderBinder struct {
	Name    string      `json:"name"`
	Value   RenderValue `json:"value"`
	Padding bool        `json:"padding,omitempty"`
}

// RenderValue records inclusive numeric bounds when the Go domain has them.
// Collection bounds describe length, with matching bounds for an array.
// An element or field has its own domain.
type RenderValue struct {
	GoType   string         `json:"go_type,omitempty"`
	LeanType string         `json:"lean_type"`
	Width    int            `json:"width,omitempty"`
	Signed   bool           `json:"signed,omitempty"`
	Min      string         `json:"min,omitempty"`
	Max      string         `json:"max,omitempty"`
	Element  *RenderValue   `json:"element,omitempty"`
	Fields   []RenderBinder `json:"fields,omitempty"`
	Skipped  []SkippedField `json:"skipped,omitempty"` // Go fields without a model
	Linked   bool           `json:"linked,omitempty"`  // a list or tree, whose number of nodes has the bounds
	Valid    string         `json:"valid,omitempty"`   // a Lean predicate that a rule assumes of its inputs
}

type planPolicy struct {
	goNames                                          bool     // name inputs after the Go parameters
	scope                                            []string // names in scope where a machine applies the root
	tagged, words, mixed, machine                    bool
	localWidths, signed, indexHelper, checkedIndices bool
	records                                          map[string]leanRecord
	shared                                           map[string]string // see SharedCopies
}

type renderPlan struct {
	support   renderSupport // Lean declarations required by this unit and every descendant.
	layout    view          // Frozen after planning. Emission copies it into its own view.
	children  []*renderPlan
	tableDefs string
	earlyStep bool
	goNames   bool
	scope     []string
	shared    bool // The model has the same function at another place.
	abi       RenderInterface
}

func hasIntBoundary(p *Program) bool {
	return slices.Contains(p.Inputs, "int") || slices.Contains(p.Results, "int")
}

func hasDirectIntBoundary(p *Program) bool {
	return p.Step == nil && hasIntBoundary(p) && !slices.Contains(p.Inputs, "[]uint64")
}

func hasFixedSigned(p *Program) bool {
	for _, types := range [][]string{p.Inputs, p.Results, p.Slots} {
		if slices.ContainsFunc(types, fixedSigned) {
			return true
		}
	}
	for _, r := range p.Records {
		for _, f := range r.Fields {
			if fixedSigned(f.Type) {
				return true
			}
		}
	}
	return visitExpressions(p, func(e *Expr) bool { return fixedSigned(e.Type) })
}

func needsSignedGraph(p *Program, legacyMixed, machine bool) bool {
	if p.Writable && !mixedUnit(p) {
		legacyMixed = false
	}
	if hasFixedSigned(p) || !machine && !legacyMixed && p.Step == nil &&
		slices.Contains(p.Inputs, "int") && !slices.Contains(p.Inputs, "[]uint64") {
		return true
	}
	for _, child := range p.Callees {
		if needsSignedGraph(child, legacyMixed || !machine && mixedGraph(child), machine) {
			return true
		}
	}
	return false
}

func planUnit(p *Program, path string, policy planPolicy) (*renderPlan, error) {
	// Legacy proofs retain their graph-wide word choices. Newly admitted
	// boundaries resolve widths locally. Only the signed int ABI passes
	// through an edge that actually transports that type.
	if policy.localWidths {
		policy.mixed = !policy.machine && mixedUnit(p)
		// Preserve the caller's representation for uint64. A tuple in a
		// helper alone must not change a Nat argument into a BitVec.
	}
	if p.Writable && !mixedUnit(p) {
		policy.mixed = false
	}
	policy.words = policy.words && !policy.mixed
	fixed := hasFixedSigned(p)
	if fixed && p.Step != nil && !p.genericLoop() {
		return nil, fmt.Errorf("%s: signed fixed-width integers require an acyclic Lean interface", p.Function)
	}
	policy.signed = fixed || !policy.machine && policy.localWidths && p.Step == nil &&
		!slices.Contains(p.Inputs, "[]uint64") &&
		(policy.signed && hasIntBoundary(p) ||
			slices.Contains(p.Inputs, "int") ||
			slices.ContainsFunc(p.Callees, hasDirectIntBoundary))
	plan := &renderPlan{earlyStep: path != "" && len(p.Callees) != 0, goNames: policy.goNames, scope: policy.scope}
	policy.scope = nil
	for i, q := range p.Callees {
		childPolicy := policy
		childPolicy.tagged = false
		// A search loop's helper consumes natural-number index bounds.
		// Standalone int functions always use the signed machine domain.
		childPolicy.indexHelper = p.Step != nil && !p.Writable && !policy.machine &&
			every(q.Inputs, "int") && slices.Equal(q.Results, []string{"int"})
		if indexedSliceRead(p) && hasIntBoundary(q) {
			childPolicy.localWidths, childPolicy.signed = true, true
		}
		childPolicy.mixed = policy.mixed || !policy.machine && mixedGraph(q)
		child, err := planUnit(q, path+CalleeNamespace(i)+".", childPolicy)
		if err != nil {
			return nil, err
		}
		_, child.shared = policy.shared[path+CalleeNamespace(i)]
		plan.children = append(plan.children, child)
		plan.support |= child.support
	}
	v, err := planLayout(p, policy)
	if err != nil {
		return nil, err
	}
	v.planValues()
	plan.abi = v.describe()
	v.closedIntegers = v.usesIntegerInstructions()
	plan.support |= v.requiredSupport()
	for i, child := range plan.children {
		ns := CalleeNamespace(i)
		if path != "" {
			ns = "_root_." + path + ns
		}
		if first := policy.shared[path+CalleeNamespace(i)]; first != "" {
			ns = "_root_." + first
		}
		edge := callInterface{
			ns: ns, encoding: child.layout.encoding, boundary: child.abi,
			padding: len(child.layout.names) > len(child.layout.p.Inputs),
		}
		if err := v.planCall(i, child.layout.p, edge); err != nil {
			return nil, err
		}
		v.calls = append(v.calls, edge)
		plan.abi.MayReject = plan.abi.MayReject || child.abi.MayReject
	}
	if p.Recursive {
		if v.encoding != optionalResult && !p.callsItself() {
			return nil, fmt.Errorf("%s: self-recursion requires an optional result", p.Function)
		}
		v.self = callInterface{encoding: v.encoding, boundary: plan.abi}
	}
	if policy.signed && v.encoding == directResult && !p.writerFault() &&
		(plan.abi.MayPanic || plan.abi.MayExhaust || plan.abi.MayReject) {
		return nil, fmt.Errorf("%s: effects require a non-total Lean interface", p.Function)
	}
	if p.Writable {
		v.orderedCalls = make(map[int]string)
	}
	v.numberCalls(p.Entry)
	v.numberCalls(p.Step)
	v.effects(p.Entry)
	v.effects(p.Step)
	for _, block := range p.Blocks {
		v.effects(block.Body)
	}
	v.tables, plan.tableDefs = tableDefs(p)
	plan.tableDefs += v.lookupDefs() + v.textDefs()
	plan.layout = *v
	return plan, v.err
}

func (v *view) planValues() {
	values := make(map[string]RenderValue)
	var resolve func(string) RenderValue
	resolve = func(t string) RenderValue {
		if value, ok := values[t]; ok {
			return value
		}
		value := valueDomain(t, v.resolveLeanType(t), v.p.Bits)
		if elem, ok := listElem(t); ok {
			element := resolve(elem)
			_, max := signedBounds(v.p.Bits)
			value.Element, value.Min, value.Max = &element, "0", strconv.FormatInt(max, 10)
		}
		if key, elem, ok := mapType(t); ok {
			_, max := signedBounds(v.p.Bits)
			entry := RenderValue{GoType: "entry of " + t, LeanType: strings.TrimPrefix(value.LeanType, "List "), Fields: []RenderBinder{{Name: "1", Value: resolve(key)}, {Name: "2", Value: resolve(elem)}}}
			value.Element, value.Min, value.Max = &entry, "0", strconv.FormatInt(max, 10)
		}
		value.Skipped = v.p.Records[t].Skipped
		if v.p.Records[t].Linked {
			// The names and the number of nodes say what its fields would.
			value.Linked, value.Min, value.Max = true, "0", strconv.FormatUint(mostNodes(v.p.Bits), 10)
			value.Skipped = v.p.Records[pointed(t)].Skipped
		}
		if v.p.validTimes && t == timeRecord {
			value.Valid = "Vergo.Time.Valid"
		}
		for i, f := range v.p.Records[t].Fields {
			value.Fields = append(value.Fields, RenderBinder{
				Name: v.records[t].projections[i], Value: resolve(f.Type),
			})
		}
		values[t] = value
		return value
	}
	for _, types := range [][]string{v.p.Inputs, v.p.Results, v.p.Slots} {
		for _, t := range types {
			resolve(t)
		}
	}
	for t := range v.p.Records {
		resolve(t)
	}
	visitExpressions(v.p, func(e *Expr) bool {
		if e.Op == sortedList {
			resolve(sequenceElem(e.Type))
		}
		if isAnswer(e) {
			resolve(e.Type)
		}
		return false
	})
	for _, q := range v.p.Callees {
		for _, types := range [][]string{q.Inputs, q.Results} {
			for _, t := range types {
				resolve(t)
			}
		}
	}
	visitExpressions(v.p, func(e *Expr) bool {
		// Tuple values are call results, with component types in the callee ABI.
		if e.Type != "tuple" {
			resolve(e.Type)
		}
		return false
	})
	v.values = values
}

func valueDomain(goType, leanType string, bits int) RenderValue {
	result := RenderValue{GoType: goType, LeanType: leanType}
	c, collection := collectionType(goType)
	switch {
	case collection:
		elemType := "Nat"
		if signedWidth(c.elem, bits) != 0 {
			elemType = "Int"
		} else if leanType != "List Nat" {
			elemType = fmt.Sprintf("BitVec %d", unsignedWidth(c.elem, bits))
		}
		element := valueDomain(c.elem, elemType, bits)
		result.Element = &element
		if c.length >= 0 {
			result.Min = strconv.Itoa(c.length)
			result.Max = result.Min
		} else {
			_, max := signedBounds(bits)
			result.Min, result.Max = "0", strconv.FormatInt(max, 10)
		}
	case signedWidth(goType, bits) != 0:
		result.Width, result.Signed = signedWidth(goType, bits), true
		min, max := signedBounds(result.Width)
		if leanType == "Nat" {
			min = 0
		}
		result.Min, result.Max = strconv.FormatInt(min, 10), strconv.FormatInt(max, 10)
	case unsignedWidth(goType, bits) != 0:
		result.Width = unsignedWidth(goType, bits)
		result.Min, result.Max = "0", strconv.FormatUint((uint64(1)<<result.Width)-1, 10)
	case goType == "bool" && (leanType == "Nat" || leanType == "Int"):
		result.Min, result.Max = "0", "1"
	}
	return result
}

// GoDomain lists what the Go type of a value guarantees and its Lean type
// does not.
func GoDomain(name string, v RenderValue, depth int) []string {
	return GoDomainWithLengths(name, v, depth, nil)
}

// GoDomainWithLengths calls limit only where the domain emits a length
// premise. The ordinary domain and the render plan remain unchanged.
func GoDomainWithLengths(name string, v RenderValue, depth int, limit func(RenderValue) string) []string {
	var out []string
	switch {
	case v.Linked:
		// Their number is what makes the length of a list fit an int.
		out = append(out, fmt.Sprintf("%[1]s.«Valid» ∧ %[1]s.«nodes» ≤ %[2]s", name, v.Max))
	case v.Valid != "":
		out = append(out, v.Valid+" "+name)
	case len(v.Fields) != 0:
		for _, f := range v.Fields {
			out = append(out, GoDomainWithLengths(name+"."+f.Name, f.Value, depth, limit)...)
		}
	case v.Element != nil:
		if strings.HasPrefix(v.LeanType, "List ") && v.Max != "" {
			if limit != nil {
				v.Max = limit(v)
			}
			out = append(out, fmt.Sprintf("(%s.length : Int) ≤ %s", name, v.Max))
		}
		x := fmt.Sprintf("vergo_x%d", depth)
		if inner := GoDomainWithLengths(x, *v.Element, depth+1, limit); len(inner) != 0 {
			if len(inner) > 1 {
				// A quantifier inside one fact must not take in the next one.
				for i := range inner {
					inner[i] = "(" + inner[i] + ")"
				}
			}
			out = append(out, fmt.Sprintf("∀ %s ∈ %s, %s", x, name, strings.Join(inner, " ∧ ")))
		}
	case (v.LeanType == "Int" || v.LeanType == "Nat") && v.Min != "" && v.Max != "":
		out = append(out, fmt.Sprintf("%s ≤ %s ∧ %s ≤ %s", v.Min, name, name, v.Max))
	}
	return out
}

func valueDomainWithType(value RenderValue, leanType string, bits int) RenderValue {
	if value.LeanType == leanType {
		return value
	}
	return valueDomain(value.GoType, leanType, bits)
}

func (v *view) describe() RenderInterface {
	p := v.p
	abi := RenderInterface{MapOrder: p.MapOrder, MapTraversals: p.MapTraversals, MapKeys: p.MapKeys, MemoryRoots: p.memoryRoots(), MemoryTriple: p.HasMemoryTriple(), MemoryPair: p.HasMemoryPair(),
		Function: p.Function, InlinedLoop: p.InlinedLoop, TypeArgs: slices.Clone(p.TypeArgs), Bits: p.Bits, Writable: p.Writable, ReadOnlyReceiver: p.ReadOnlyReceiver, WritableReceiver: p.WritableReceiver,
		NewResults:      slices.Clone(p.NewResults),
		NilResults:      slices.Clone(p.NilResults),
		ReturnsReceiver: p.ReturnsReceiver, PointerValues: p.pointerValues(), LinkedValues: p.linkedValues(), InterfaceValues: p.hasVariants(), SealedInterfaces: p.hasSealed(false), TrustedInterfaces: p.hasSealed(true), FreeLocks: p.takesLocks(), ErrorValues: p.hasErrors(), ErrorTexts: p.hasErrorTexts(), ComparableErrors: p.comparesErrors(), NilLists: p.hasNilPairs(),
		UnknownCalls: slices.Clone(p.Unknown), NonNilInputs: p.NonNilInputs,
		Declaration: v.declaration(),
		LeanResult:  v.out, MayExhaust: v.summary.MayExhaust, MayPanic: v.summary.MayPanic,
	}
	switch v.encoding {
	case scalarResult:
		abi.Adapter = "scalar-outcome"
	case stepResult:
		abi.Adapter = "scan-step"
	case optionalResult:
		abi.Adapter = "checked-option"
	case panicResult:
		abi.Adapter = "panic-outcome"
		if p.FailureState {
			abi.Adapter = MemoryOutcomeAdapter
		}
	case directResult:
		abi.Adapter = "direct"
		if p.writerFault() {
			abi.Adapter = writerFaultAdapter
		}
	}
	sig := p.signature()
	parameters := make(map[string]string, len(p.Inputs))
	for i, name := range v.arguments {
		parameters[name] = sig.input(i).id
	}
	for i, name := range v.names {
		t, ok := parameters[name]
		value := v.values[t]
		switch {
		case v.encoding == scalarResult:
			value = valueDomain(t, "Nat", p.Bits)
		case !ok:
			value.LeanType = "Nat"
			if v.encoding == stepResult && i < 2 {
				value.LeanType = "List Nat"
			}
		}
		abi.Binders = append(abi.Binders, RenderBinder{Name: name, Value: value, Padding: !ok})
	}
	for i := range p.Results {
		t := sig.result(i).id
		abi.Results = append(abi.Results, valueDomainWithType(v.values[t], v.resultTypes[i], p.Bits))
	}
	for i := range p.Slots {
		abi.Slots = append(abi.Slots, v.values[sig.slot(i).id])
	}
	if p.takesFuel() {
		abi.Adapter = "fuel-step"
		abi.Binders = append(abi.Binders, RenderBinder{Name: "fuel", Value: RenderValue{LeanType: "Nat"}, Padding: true})
	}
	if !v.machine && !v.wrapInt() {
		// acyclicChecks also guards the signed quotient, even when the
		// divisor is a nonzero constant.
		abi.MayReject = v.summary.checkedInt || v.acyclicCalls != nil && visitExpressions(p, func(e *Expr) bool {
			return e.Type == "int" && e.Op == "/"
		})
	}
	if p.HasUnwind() {
		abi.Adapter = UnwindAdapter
	}
	return abi
}

// Support is a property of the emitted call graph. A partial callee can
// require Outcome declarations even if its caller returns Option.
type renderSupport uint32

const (
	supportRune renderSupport = 1 << iota
	supportInteger
	supportPanic
	supportExecution
	supportMemory
	supportBindOr
	supportRun
	supportOption
	supportStepwise
	supportFloat
	supportSearch
	supportTextSearch
	supportFloatArith
	supportDecimal
	supportPadded
	supportDigest
	supportAnswers
	supportSort
	supportFloatOrder
	supportCompact
	supportZones
)

func (v *view) requiredSupport() renderSupport {
	var needs renderSupport
	if visitExpressions(v.p, func(e *Expr) bool { return e.Op == "decode-rune" || e.Op == "next-offset" }) {
		needs |= supportRune
	}
	if v.p.usesFloats() {
		needs |= supportFloat
	}
	if visitExpressions(v.p, func(e *Expr) bool { return byteSearch(e.Op) }) {
		needs |= supportSearch
	}
	if visitExpressions(v.p, func(e *Expr) bool { return e.Op == textSearch }) {
		needs |= supportTextSearch
	}
	if v.p.asksZones() {
		needs |= supportZones
	}
	if v.p.usesDates() {
		needs |= supportZones | supportPanic // for In and Date without a location
	}
	if v.p.usesSort() {
		needs |= supportSort
	}
	if v.p.UsesDigest() {
		needs |= supportDigest
	}
	if visitExpressions(v.p, func(e *Expr) bool { return e.Op == sortedList && sorters[e.Value].order == compaction }) {
		needs |= supportCompact
	}
	if v.p.writesNumbers() {
		needs |= supportDecimal
	}
	if visitExpressions(v.p, func(e *Expr) bool { return e.Op == paddedText }) {
		needs |= supportPadded
	}
	if v.p.World != 0 || v.p.asksSteady() {
		needs |= supportAnswers
	}
	if v.p.calculatesFloats() {
		needs |= supportFloatArith
	}
	if visitExpressions(v.p, func(e *Expr) bool { return floatOrders(e.Op) }) {
		needs |= supportFloatOrder
	}
	if v.p.stepwise() {
		needs |= supportStepwise
	}
	if v.closedIntegers {
		needs |= supportInteger
	}
	if v.p.writerFault() {
		needs |= supportPanic | supportExecution
	}
	if v.p.OwnFuel {
		needs |= supportRun
	}
	switch v.encoding {
	case panicResult:
		needs |= supportPanic
		if v.p.FailureState {
			needs |= supportMemory | supportBindOr
		}
	case optionalResult:
		needs |= supportOption
	case stepResult:
		if v.p.catchesPanics() {
			needs |= supportPanic | supportBindOr
		}
	}
	return needs
}

func (v *view) planCall(id int, q *Program, edge callInterface) error {
	fail := func(reason string) error {
		var site *Expr
		visitExpressions(v.p, func(e *Expr) bool {
			if e.Op != "call" || e.ID != id {
				return false
			}
			site = e
			return true
		})
		return v.p.renderError(site, fmt.Sprintf("incompatible call to %s: %s", q.Function, reason))
	}
	if edge.boundary.Bits != q.Bits || q.Bits != v.p.Bits {
		return fail("target width differs from callee")
	}
	if edge.boundary.ReadOnlyReceiver != q.ReadOnlyReceiver || edge.boundary.MapOrder != q.MapOrder ||
		edge.boundary.MemoryRoots != q.memoryRoots() || edge.boundary.MemoryPair != q.HasMemoryPair() || edge.boundary.MemoryTriple != q.HasMemoryTriple() {
		return fail("argument roles differ from callee")
	}
	if edge.boundary.Writable != q.Writable || edge.boundary.WritableReceiver != q.WritableReceiver || edge.boundary.ReturnsReceiver != q.ReturnsReceiver {
		return fail("post-state effect differs from callee")
	}
	if !slices.Equal(edge.boundary.NewResults, q.NewResults) || !slices.Equal(edge.boundary.NilResults, q.NilResults) {
		return fail("new structs differ from callee")
	}
	if len(edge.boundary.Results) != len(q.Results) {
		return fail("result count differs from callee")
	}
	switch edge.encoding {
	case stepResult:
		if v.p.OwnFuel && q.takesFuel() {
			break
		}
		if v.encoding == stepResult && v.p.Step == nil && q.Step != nil &&
			slices.Equal(q.Inputs, []string{"[]uint64", "uint64"}) &&
			slices.Equal(q.Results, []string{"int"}) {
			return nil // Legacy scan adapts the padded binder and the Step result.
		}
		return fail("scan Step requires the scan compatibility adapter")
	case optionalResult:
		switch {
		case v.acyclicCalls != nil && (acyclicSignedSlice(q) || indexedSliceRead(q)):
		case v.p.Writable && (q.Writable || acyclicSignedSlice(q)):
		case v.encoding == optionalResult && v.p.Step != nil && q.Step == nil && every(q.Inputs, "int"):
		default:
			return fail("optional result has no compatible effect handler")
		}
	case panicResult:
		if v.encoding != panicResult && !v.p.catchesPanics() && v.acyclicCalls == nil && !(v.p.Writable && v.p.Step == nil) {
			return fail("panic outcome has no compatible effect handler")
		}
	case directResult:
	default:
		return fail("unsupported result adapter")
	}
	if edge.padding {
		return fail("unexpected padded argument list")
	}
	arguments := len(edge.boundary.Binders)
	if q.takesFuel() {
		arguments--
	}
	if arguments != len(q.Inputs) {
		return fail("argument count differs from callee")
	}
	sig := q.signature()
	check := func(position string, i int, b binding, callee RenderValue) error {
		t := b.id
		caller := v.values[t]
		if t != callee.GoType {
			return fail(fmt.Sprintf("%s %d expects %s, got %s", position, i+1, t, callee.GoType))
		}
		if caller.Width != callee.Width || caller.Signed != callee.Signed || callee.Width != b.width || callee.Signed != b.signed {
			return fail(fmt.Sprintf("%s %d has inconsistent width or signedness for %s", position, i+1, t))
		}
		if (isCollection(t) || isList(t) || isMap(t)) && (caller.Min != callee.Min || caller.Max != callee.Max ||
			!sameElements(caller, callee)) {
			return fail(fmt.Sprintf("%s %d has inconsistent collection domain for %s", position, i+1, t))
		}
		if caller.LeanType != callee.LeanType {
			return fail(fmt.Sprintf("%s %d represents %s as %s in the caller and %s in the callee", position, i+1, t, caller.LeanType, callee.LeanType))
		}
		return nil
	}
	for i := range q.Inputs {
		if err := check("argument", i, sig.input(i), edge.boundary.Binders[i].Value); err != nil {
			return err
		}
	}
	for i := range q.Results {
		result := sig.result(i)
		position := "result"
		if result.role == writeSlice || result.role == writeReceiver {
			position = "post-state"
		}
		if err := check(position, i, result, edge.boundary.Results[i]); err != nil {
			return err
		}
	}
	return nil
}

// sameElements compares what two collections hold. Only a rule says that its
// times are valid. The functions that it calls take any time, valid or not.
func sameElements(a, b RenderValue) bool {
	return reflect.DeepEqual(anyTimes(a).Element, anyTimes(b).Element)
}

// anyTimes returns a copy of v that does not say which times are valid.
func anyTimes(v RenderValue) RenderValue {
	v.Valid = ""
	if v.Element != nil {
		element := anyTimes(*v.Element)
		v.Element = &element
	}
	v.Fields = slices.Clone(v.Fields)
	for i := range v.Fields {
		v.Fields[i].Value = anyTimes(v.Fields[i].Value)
	}
	return v
}

const MemoryOutcomeAdapter = "memory-outcome"

// ValidScalarHelpers checks the evidence for scalar and snapshot calls.
// A receipt has no IR body, but retains all target domains and effects.
func (root RenderInterface) ValidScalarHelpers() bool {
	var copied func(RenderValue) bool
	if root.MemoryWidth() != 0 && root.Adapter != "fuel-step" {
		copied = root.validCopy
	}
	return root.validScalarHelpers(root.Adapter == MemoryOutcomeAdapter, copied)
}

// validCopy checks an input of a helper that takes copies of strings and
// structs. A copy of what a pointer of root holds must have exactly its domain.
func (root RenderInterface) validCopy(x RenderValue) bool {
	if !strings.HasPrefix(x.GoType, "record:") {
		v := view{p: &Program{Bits: root.Bits}, machine: true, signed: true}
		return (scalarType(x.GoType) || x.GoType == "string" || x.GoType == errorFlag || x.GoType == dependencyFlag) && reflect.DeepEqual(x, valueDomain(x.GoType, v.resolveLeanType(x.GoType), root.Bits))
	}
	if w := root.MemoryWidth(); w > len(root.Binders)/2 || root.Binders[w].Value.GoType == x.GoType {
		return root.readerInput(x)
	}
	return strings.HasPrefix(x.LeanType, "GoRecords.") && !slices.ContainsFunc(x.Fields, func(f RenderBinder) bool { return !root.validCopy(f.Value) })
}

// validScalarHelpers checks the helpers that root calls. With copied, they can
// take the copies that it accepts, and so can the helpers that they call.
func (root RenderInterface) validScalarHelpers(allowPanic bool, copied func(RenderValue) bool) bool {
	v := view{p: &Program{Bits: root.Bits}, machine: true, signed: true}
	valid := func(x RenderValue) bool {
		return scalarType(x.GoType) && reflect.DeepEqual(x, valueDomain(x.GoType, v.resolveLeanType(x.GoType), root.Bits))
	}
	loop := root.Adapter == "fuel-step" && root.MemoryWidth() == 0
	for _, c := range root.Callees {
		if loop && (root.computes(c, !root.Writable) || root.computesStruct(c, !root.Writable && !root.WritableReceiver && !root.ReadOnlyReceiver)) {
			continue
		}
		if c.ReadOnlyReceiver || c.WritableReceiver {
			if root.MemoryWidth() == 0 || root.Adapter == "fuel-step" || !root.validPointerMethod(c, allowPanic) {
				return false
			}
			continue
		}
		if len(c.Results) > 0 && strings.HasPrefix(c.Results[0].GoType, "record:") {
			if !root.validSnapshotWriter(c, valid) {
				return false
			}
			continue
		}
		if len(c.Results) != 1 {
			return false
		}
		adapter, out := "direct", c.Results[0].LeanType
		if c.MayPanic {
			if !allowPanic {
				return false
			}
			adapter, out = "panic-outcome", "Vergo.Outcome "+par(out)
		}
		if c.Adapter != adapter || c.Bits != root.Bits || c.MayExhaust || c.MayReject ||
			c.MapOrder || c.MemoryRoots != 0 || c.MemoryTriple || c.MemoryPair || c.Writable || c.WritableReceiver || c.ReadOnlyReceiver || len(c.Slots) != 0 ||
			!valid(c.Results[0]) || c.LeanResult != out {
			return false
		}
		for i, b := range c.Binders {
			if !c.MayPanic && i == 0 && !b.Padding && len(c.Callees) == 0 && root.readerInput(b.Value) {
				continue
			}
			if copied != nil && !c.MayPanic && !b.Padding && copied(b.Value) {
				continue
			}
			if b.Padding || !valid(b.Value) {
				return false
			}
		}
		if !c.validScalarHelpers(allowPanic && c.MayPanic, copied) {
			return false
		}
	}
	return true
}

// computes reports whether c returns nothing or only scalars, strings, errors, arrays,
// slices and structs of those, and takes only these and what root reads. A function that
// takes fuel allows this in its helpers, and in all that they call.
func (root RenderInterface) computes(c RenderInterface, allowPanic bool) bool {
	bits := root.Bits
	var value func(x RenderValue) bool
	value = func(x RenderValue) bool {
		if strings.HasPrefix(x.GoType, "record:") {
			return strings.HasPrefix(x.LeanType, "GoRecords.") && !slices.ContainsFunc(x.Fields, func(f RenderBinder) bool { return f.Padding || !value(f.Value) })
		}
		if elem, ok := listElem(x.GoType); ok {
			_, longest := signedBounds(bits)
			return x.Element != nil && x.Element.GoType == elem && value(*x.Element) &&
				reflect.DeepEqual(x, RenderValue{GoType: x.GoType, LeanType: "List " + par(x.Element.LeanType), Element: x.Element, Min: "0", Max: strconv.FormatInt(longest, 10)})
		}
		if key, elem, ok := mapType(x.GoType); ok {
			if x.Element == nil || len(x.Element.Fields) != 2 {
				return false
			}
			k, e := x.Element.Fields[0], x.Element.Fields[1]
			_, longest := signedBounds(bits)
			entry := RenderValue{GoType: "entry of " + x.GoType, LeanType: par(par(k.Value.LeanType) + " × " + par(e.Value.LeanType)), Fields: x.Element.Fields}
			return k.Value.GoType == key && e.Value.GoType == elem && k.Name == "1" && e.Name == "2" && !k.Padding && !e.Padding && value(k.Value) && value(e.Value) &&
				reflect.DeepEqual(x, RenderValue{GoType: x.GoType, LeanType: "List " + entry.LeanType, Element: &entry, Min: "0", Max: strconv.FormatInt(longest, 10)})
		}
		v := view{p: &Program{Bits: bits}, machine: true, signed: true}
		return (carried(x.GoType) || x.GoType == errorFlag || isSlice(x.GoType) || isArray(x.GoType)) && reflect.DeepEqual(x, valueDomain(x.GoType, v.resolveLeanType(x.GoType), bits))
	}
	binders, loops := c.Binders, c.Adapter == "fuel-step"
	if loops {
		n := len(binders) - 1
		if n < 0 || !binders[n].Padding || binders[n].Name != "fuel" || binders[n].Value.LeanType != "Nat" {
			return false
		}
		binders = binders[:n]
	}
	if c.Bits != bits || c.MayExhaust != loops || c.MayReject || c.MapOrder || c.MemoryWidth() != 0 || c.Writable || !c.passesReceiver() ||
		!loops && len(c.Slots) != 0 || c.MayPanic && !allowPanic ||
		slices.ContainsFunc(binders, func(b RenderBinder) bool { return b.Padding || !value(b.Value) && !root.readerInput(b.Value) }) {
		return false
	}
	types := make([]string, len(c.Results))
	for i, r := range c.Results {
		if !value(r) {
			return false
		}
		types[i] = r.LeanType
	}
	adapter, out := "direct", strings.Join(types, " × ")
	if len(types) == 0 {
		out = "Unit" // A function without results can still panic.
	}
	switch {
	case loops:
		adapter, out = "fuel-step", "Step"
	case c.MayPanic:
		adapter, out = "panic-outcome", "Vergo.Outcome "+par(out)
	}
	return c.Adapter == adapter && c.LeanResult == out &&
		!slices.ContainsFunc(c.Callees, func(q RenderInterface) bool {
			return !root.computes(q, c.MayPanic) || q.Adapter == "fuel-step" && !loops
		})
}

// passesReceiver reports whether c is no pointer method, or takes the state of
// its receiver as its first argument and gives back the state that it leaves.
func (c RenderInterface) passesReceiver() bool {
	if !c.ReadOnlyReceiver && !c.WritableReceiver {
		return true
	}
	return c.ReadOnlyReceiver != c.WritableReceiver && len(c.Binders) != 0 &&
		strings.HasPrefix(c.Binders[0].Value.GoType, "record:") &&
		(c.ReadOnlyReceiver || len(c.Results) != 0 && reflect.DeepEqual(c.Binders[0].Value, c.Results[len(c.Results)-1]))
}

// computesStruct reports whether c is a method that takes and gives back its
// receiver as a value, or a constructor, as a loop allows on its own structs.
func (root RenderInterface) computesStruct(c RenderInterface, allowPanic bool) bool {
	bits := root.Bits
	if c.Bits != bits || c.MayExhaust || c.MayReject || c.MayPanic && !allowPanic || c.MapOrder || c.MemoryWidth() != 0 || c.Writable || len(c.Slots) != 0 || len(c.Results) == 0 {
		return false
	}
	record := func(x RenderValue) bool { return strings.HasPrefix(x.GoType, "record:") }
	switch {
	case c.ReadOnlyReceiver && c.WritableReceiver:
		return false
	case c.ReadOnlyReceiver || c.WritableReceiver:
		if len(c.Binders) == 0 || !record(c.Binders[0].Value) || c.WritableReceiver && !reflect.DeepEqual(c.Results[len(c.Results)-1], c.Binders[0].Value) {
			return false
		}
	case len(c.NewResults) == 0:
		return false
	}
	if slices.ContainsFunc(c.Binders, func(b RenderBinder) bool { return b.Padding || !b.Value.valid(bits) }) {
		return false
	}
	types := make([]string, len(c.Results))
	for i, r := range c.Results {
		if !r.valid(bits) {
			return false
		}
		types[i] = r.LeanType
	}
	adapter, out := "direct", strings.Join(types, " × ")
	if c.MayPanic {
		adapter, out = "panic-outcome", "Vergo.Outcome "+par(out)
	}
	return c.Adapter == adapter && c.LeanResult == out &&
		!slices.ContainsFunc(c.Callees, func(q RenderInterface) bool {
			return !root.computes(q, c.MayPanic) && !root.computesStruct(q, c.MayPanic)
		})
}

// valid reports whether x has exactly the domain of its Go type. It checks the
// fields of a struct, whose names only the IR has.
func (x RenderValue) valid(bits int) bool {
	if strings.HasPrefix(x.GoType, "record:") {
		return strings.HasPrefix(x.LeanType, "GoRecords.") && !slices.ContainsFunc(x.Fields, func(f RenderBinder) bool { return !f.Value.valid(bits) })
	}
	if elem, ok := listElem(x.GoType); ok {
		return x.Element != nil && x.Element.GoType == elem && x.LeanType == "List "+par(x.Element.LeanType) && x.Element.valid(bits)
	}
	v := view{p: &Program{Bits: bits}, machine: true, signed: true}
	return reflect.DeepEqual(x, valueDomain(x.GoType, v.resolveLeanType(x.GoType), bits))
}

// validPointerMethod checks a method that root calls through a pointer input. It
// must take the snapshot of root's own structs, and give one back if it writes.
func (root RenderInterface) validPointerMethod(c RenderInterface, allowPanic bool) bool {
	w := root.MemoryWidth()
	if w > len(root.Binders)/2 || len(c.Binders) == 0 || len(c.Results) == 0 || c.Bits != root.Bits || c.MayExhaust || c.MayReject ||
		c.MapOrder || c.MemoryWidth() != 0 || c.Writable || c.ReadOnlyReceiver == c.WritableReceiver || len(c.Slots) != 0 ||
		slices.ContainsFunc(c.Binders, func(b RenderBinder) bool { return b.Padding || !root.validCopy(b.Value) }) {
		return false
	}
	state := root.Binders[w].Value
	if !reflect.DeepEqual(c.Binders[0].Value, state) || c.WritableReceiver && !reflect.DeepEqual(c.Results[len(c.Results)-1], state) {
		return false
	}
	types := make([]string, len(c.Results))
	for i, r := range c.Results {
		if !root.validCopy(r) {
			return false
		}
		types[i] = r.LeanType
	}
	adapter, out := "direct", strings.Join(types, " × ")
	if c.MayPanic {
		if !allowPanic || c.WritableReceiver {
			return false // The panic would hide what the method wrote.
		}
		adapter, out = "panic-outcome", "Vergo.Outcome "+par(out)
	}
	return c.Adapter == adapter && c.LeanResult == out
}

func (p *Program) memoryRoots() int {
	if p.capabilities().has(recordSnapshots) {
		return p.MemoryWidth()
	}
	return 0
}

// MemoryWidth decodes the snapshot arity in both old and new receipts.
func (root RenderInterface) MemoryWidth() int {
	if root.MemoryPair {
		return 2
	}
	if root.MemoryTriple {
		return 3
	}
	return root.MemoryRoots
}

func (root RenderInterface) readerInput(x RenderValue) bool {
	if w := root.MemoryWidth(); w >= 1 && w <= len(root.Binders)/2 {
		return reflect.DeepEqual(root.Binders[w].Value, x)
	}
	return root.Adapter == "fuel-step" && (isSlice(x.GoType) || isList(x.GoType) || isMap(x.GoType)) && slices.ContainsFunc(root.Binders, func(b RenderBinder) bool { return !b.Padding && reflect.DeepEqual(b.Value, x) })
}

func memoryOutcomeType(results []string, width int) string {
	return "Vergo.MemoryOutcome " + par(strings.Join(results, " × ")) + " " + par(strings.Join(results[len(results)-width:], " × "))
}

// ValidFailureState checks the panic payload against the recorded result domains.
func (root RenderInterface) ValidFailureState() bool {
	if root.Adapter != MemoryOutcomeAdapter {
		return !strings.HasPrefix(root.LeanResult, "Vergo.MemoryOutcome ")
	}
	w := root.MemoryWidth()
	if w < 1 || !root.MayPanic || root.MayExhaust || root.MayReject || len(root.Results) < w {
		return false
	}
	types := make([]string, len(root.Results))
	for i, r := range root.Results {
		types[i] = r.LeanType
	}
	return root.LeanResult == memoryOutcomeType(types, w)
}

const writerFaultAdapter = "writer-failure"

// A writer specialization has either a success or a failure edge.
// All pointer arguments and their snapshots must retain the caller's record domain.
func (root RenderInterface) validSnapshotWriter(c RenderInterface, scalar func(RenderValue) bool) bool {
	w, n := root.MemoryWidth(), len(c.Results)
	loop := root.Adapter == "fuel-step" && root.MayExhaust && len(root.Slots) >= w
	if w < 1 || root.Adapter != MemoryOutcomeAdapter && root.Adapter != "direct" && !loop ||
		w > len(root.Binders)/2 || len(c.Binders) < n || c.Bits != root.Bits ||
		c.MayExhaust || c.MayReject || c.MapOrder || c.MemoryRoots != 0 || c.MemoryTriple || c.MemoryPair || c.Writable || c.WritableReceiver ||
		c.ReadOnlyReceiver || len(c.Slots) != 0 || len(c.Callees) != 0 || len(c.TypeArgs) != 0 {
		return false
	}
	t := root.Binders[w].Value
	if loop {
		for _, slot := range root.Slots[len(root.Slots)-w:] {
			if !reflect.DeepEqual(slot, t) {
				return false
			}
		}
	}
	for i, b := range c.Binders {
		if b.Padding {
			return false
		}
		if i < n {
			if !reflect.DeepEqual(t, b.Value) || !reflect.DeepEqual(t, c.Results[i]) {
				return false
			}
		} else if !scalar(b.Value) {
			return false
		}
	}
	state := strings.Repeat(t.LeanType+" × ", n-1) + t.LeanType
	if c.MayPanic {
		return (loop || root.Adapter == MemoryOutcomeAdapter) && c.Adapter == writerFaultAdapter && c.LeanResult == "Vergo.Failure "+par(state)
	}
	return c.Adapter == "direct" && c.LeanResult == state
}
