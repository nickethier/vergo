package core

import (
	"encoding/hex"
	"fmt"
	"go/token"
	"reflect"
	"slices"
	"strconv"
	"strings"
)

const (
	maxIRDepth = 128
	maxIRSize  = 16384
)

// Validate checks the structured SSA tree before evaluation or quotation.
// Both sides of a branch must be valid, even for a constant condition. Reads,
// arithmetic faults and termination remain obligations of the execution model.
func Validate(p *Program) error {
	_, err := validatedProjection(p)
	return err
}

// Check both the source call graph and the execution-equivalent shape
// consumed by the Lean backend. Never trust a serialized budget flag.
func validatedProjection(p *Program) (*Program, error) {
	if err := validateGraph(p); err != nil {
		return nil, err
	}
	if q := p.sharedCallee(); q != nil {
		projected, err := p.projectLoopCall(q)
		if err != nil {
			return nil, err
		}
		if err := validateGraph(projected); err != nil {
			return nil, fmt.Errorf("loop continuation: %w", err)
		}
		return projected, nil
	}
	return p, nil
}

func validateGraph(p *Program) error {
	// Bound total traversal work, including transitive callees and repeated IR subtrees.
	// Half of this is too little for two copies of url.Parse, which a rule about
	// two constant addresses needs.
	v := validation{remaining: 1 << 17, records: make(map[string]Record)}
	return v.program(p)
}

type validation struct {
	// Charge each expanded occurrence, including shared subtrees. Limit
	// depth independently so cyclic hand-built IR fails without overflowing.
	records   map[string]Record
	remaining int
	stack     []*Program
	ownership map[*Program]*sliceSummary
}

func (v *validation) charge(n, depth int) error {
	if depth > maxIRDepth || n > v.remaining {
		return refusal{fmt.Errorf("IR exceeds depth or expanded size limit"), errLimit}
	}
	v.remaining -= n
	return nil
}

func number(t string) bool {
	return goInteger(t, 64).width != 0
}

func supportedValueType(p *Program, t string) bool {
	_, record := p.Records[t]
	return scalarType(t) || isCollection(t) || t == zoneType || t == dependencyFlag || record
}

// supportedList reports whether t is a slice of strings, Booleans or structs.
func (p *Program) supportedList(t string) bool {
	elem, ok := listElem(t)
	_, record := p.Records[elem]
	return ok && (record || elem == "string" || elem == "bool" || float(elem))
}

// recordMap reports whether t is a map that a record can hold.
func recordMap(p *Program, t string) bool {
	key, elem, ok := mapType(t)
	return ok && mapKey(key) && p.mapElement(elem)
}

// innermost returns the type of the elements of a map that is no map itself,
// without the slice around it.
func innermost(t string) string {
	for {
		_, elem, ok := mapType(t)
		if !ok {
			break
		}
		t = elem
	}
	if elem, ok := listElem(t); ok {
		return elem
	}
	return t
}

type recordDetails struct {
	depth, size int
	comparable  bool
	snapshot    bool // Named records with only scalar leaves.
	receiver    bool // Named records with only scalar and collection leaves.
	partial     bool // Some Go field at any depth has no model.
}

// Walk the schema DAG before checking expressions or traversing native values.
// The expanded depth and size bounds also apply when a schema is shared.
func inspectRecords(records map[string]Record) (map[string]recordDetails, error) {
	details := make(map[string]recordDetails, len(records))
	active := make(map[string]bool)
	var visit func(string, int) (recordDetails, error)
	visit = func(id string, depth int) (recordDetails, error) {
		if depth > maxIRDepth {
			return recordDetails{}, fmt.Errorf("record exceeds depth limit")
		}
		if active[id] {
			return recordDetails{}, fmt.Errorf("cyclic record schema %q", id)
		}
		if d, ok := details[id]; ok {
			return d, nil
		}
		active[id] = true
		r := records[id]
		named := !r.Pointer && !r.Variant && r.Name != "" && strings.HasSuffix(recordBase(id), "."+r.Name)
		d := recordDetails{size: 1 + len(r.Skipped), comparable: len(r.Skipped) == 0 && !r.Pointer && !r.Variant, partial: len(r.Skipped) != 0, snapshot: named, receiver: named}
		if r.Variant {
			d.receiver = true // It never changes. validatePointers looks at what an error holds.
		}
		for _, f := range r.Fields {
			member := recordDetails{size: 1, comparable: !isSequence(f.Type) && !float(f.Type) && !isMap(f.Type) && f.Type != dependencyFlag, snapshot: scalarType(f.Type) || f.Type == "string", receiver: receiverLeaf(f.Type) || isMap(f.Type) || f.Type == dependencyFlag}
			if _, ok := records[f.Type]; ok {
				var err error
				member, err = visit(f.Type, depth+1)
				if err != nil {
					return recordDetails{}, err
				}
			} else if elem, ok := listElem(f.Type); ok && records[elem].Fields != nil {
				inner, err := visit(elem, depth+1)
				if err != nil {
					return recordDetails{}, err
				}
				member.size, member.depth = member.size+inner.size, inner.depth
			} else if elem := innermost(f.Type); records[elem].Fields != nil {
				inner, err := visit(elem, depth+1)
				if err != nil {
					return recordDetails{}, err
				}
				member.size, member.depth = member.size+inner.size, inner.depth
			}
			d.size += member.size
			d.depth = max(d.depth, member.depth+1)
			d.comparable = d.comparable && member.comparable
			d.snapshot = d.snapshot && member.snapshot
			d.receiver = d.receiver && member.receiver
			d.partial = d.partial || member.partial
			if d.size > maxIRSize || d.depth > maxIRDepth {
				return recordDetails{}, refusal{fmt.Errorf("record schema %q exceeds depth or expanded size limit", id), errLimit}
			}
		}
		delete(active, id)
		details[id] = d
		return d, nil
	}
	for id := range records {
		if _, err := visit(id, 0); err != nil {
			return nil, err
		}
	}
	return details, nil
}

func sliceWindowInputs(inputs []string) bool {
	return len(inputs) > 0 && isSlice(inputs[0]) && scalarTypes(inputs[1:])
}

// readsLists reports whether nothing in the unit can write memory that an
// input shares, so that every element keeps its value during the call.
func (p *Program) readsLists() bool {
	switch p.capabilities() &^ (loopControl | receiverReader) {
	case valueIR, branchStores, explicitFuel, explicitFuel | branchStores:
		return true
	case valueIR | receiverWriter, branchStores | receiverWriter, explicitFuel | receiverWriter:
		// The receiver must not be an element of a slice. Whether a slice shares
		// one of its arrays is checked at each store.
		return len(p.Inputs) != 0 && !slices.ContainsFunc(p.Inputs, func(t string) bool { return p.elementHolds(t, p.Inputs[0], false) })
	}
	return false
}

// elementHolds reports whether an element of a slice in a value of type t is or
// contains a value of type inner.
func (p *Program) elementHolds(t, inner string, element bool) bool {
	if element && t == inner {
		return true
	}
	if elem, ok := listElem(t); ok {
		return p.elementHolds(elem, inner, true)
	}
	return slices.ContainsFunc(p.Records[t].Fields, func(f Field) bool { return p.elementHolds(f.Type, inner, element) })
}

func scalarTypes(ts []string) bool {
	return !slices.ContainsFunc(ts, func(t string) bool { return !scalarType(t) })
}

// The leading Bool selects a second loop phase, nested or sequential.
// A second Bool selects a preliminary pair of scans using the same cursors.
func nestedHeaders(p *Program) bool {
	return p.Writable && (slices.Equal(p.Slots, []string{"bool", "int", "int", "[]uint64"}) ||
		slices.Equal(p.Slots, []string{"bool", "bool", "int", "int", "[]uint64"}))
}

// Four loop headers can share three integer registers and a memory
// version. The first two slots encode the header number in binary.
func threeCursorLoop(p *Program) bool {
	return p.Writable && slices.Equal(p.Slots, []string{"bool", "bool", "int", "int", "int", "[]uint64"})
}

// These bound the general layout of several loops that write a slice: a binary
// tag for the next header, then integer registers, then the memory version. An
// older layout never has this many registers.
const (
	minWindowRegisters = 4
	maxWindowRegisters = 16
	maxWindowLoops     = 8
)

func generalWindow(p *Program) bool {
	if !p.Writable || p.genericLoop() {
		return false
	}
	tags := 0
	for tags < len(p.Slots) && p.Slots[tags] == "bool" {
		tags++
	}
	n := len(p.Slots) - 1 - tags
	return tags > 0 && 1<<tags <= maxWindowLoops && n >= minWindowRegisters && n <= maxWindowRegisters &&
		every(p.Slots[tags:tags+n], "int") && p.Slots[tags+n] == "[]uint64"
}

func sliceTransformer(p *Program) bool {
	return p.Writable && slices.Equal(p.Results, []string{"[]uint64"})
}

func writableCallee(p *Program) bool {
	return p.Writable || acyclicSignedSlice(p) || summarizeEffects(p).ScalarOnly
}

func hasWritableCallees(p *Program) bool {
	return slices.ContainsFunc(p.Callees, sliceTransformer)
}

func scalarType(t string) bool { return t == "bool" || number(t) || float(t) }

// carried reports whether an ordinary loop can keep a value of type t from one
// visit to the next. A string never changes, so it works like a number.
func carried(t string) bool { return t == "string" || t == dependencyFlag || scalarType(t) }

func (v *validation) program(p *Program) error {
	if err := p.checkCapabilities(len(v.stack) == 0); err != nil {
		return err
	}
	if p.Step == nil {
		q := p.sharedCallee()
		if q != nil && p.InlinedLoop != q.Package+"."+q.Function || q == nil && p.InlinedLoop != "" {
			return fmt.Errorf("inconsistent forwarded loop origin")
		}
	}
	if p.Erased&^(erasedNew|erasedItoa|erasedConcat|erasedErrorf|erasedVariable|erasedTable|erasedSearch|erasedNumError|erasedTextSearch|erasedSprintf|erasedFormat|erasedOutside|erasedLocks|erasedHandover|erasedMapClone|erasedPrinting|erasedReadAll|erasedPadding|erasedReadLimited|erasedReadStruct|erasedSets|erasedCompare|erasedLog|erasedDigest|erasedErrorText|erasedSlices|erasedContexts) != 0 {
		return fmt.Errorf("unknown erased operation")
	}
	if len(p.Variables) != 0 && p.Erased&(erasedTable|erasedVariable) == 0 || !slices.IsSorted(p.Variables) {
		return fmt.Errorf("inconsistent package variables")
	}
	if p.Bits != 32 && p.Bits != 64 {
		return fmt.Errorf("invalid target width")
	}
	if len(p.Blocks) > 0 && (len(v.stack) != 0 || len(p.Blocks) > maxIRSize ||
		p.capabilities() != valueIR && p.capabilities() != explicitFuel|loopControl ||
		len(p.Callees) != 0 || !scalarTypes(p.Inputs) || !scalarTypes(p.Results)) {
		return fmt.Errorf("invalid shared block boundary")
	}
	if p.HasStorage() {
		return validateStorage(p)
	}
	if p.HasUnwind() && !p.validUnwindBoundary() {
		return fmt.Errorf("invalid unwind boundary")
	}
	if len(v.stack) >= 32 {
		return refusal{fmt.Errorf("excessive call depth"), errLimit}
	}
	for _, parent := range v.stack {
		if parent == p || (p.Function != "" && p.Package == parent.Package && p.Function == parent.Function) {
			return fmt.Errorf("recursive call")
		}
		if parent.Bits != p.Bits {
			return fmt.Errorf("incompatible callee target width")
		}
	}
	v.stack = append(v.stack, p)
	defer func() { v.stack = v.stack[:len(v.stack)-1] }()
	if err := v.charge(1+len(p.Inputs)+len(p.Results)+len(p.Slots), 0); err != nil {
		return err
	}
	w := p.MemoryWidth()
	if p.hasMemory() && (w < 1 || w > maxIRDepth || len(p.Inputs) < 2*w || len(p.Results) < w) {
		return fmt.Errorf("invalid memory root count")
	}
	if p.genericLoop() && p.hasMemory() {
		n := len(p.Slots)
		if !p.FailureState || n < w || !scalarTypes(p.Slots[:n-w]) || !slices.Equal(p.Slots[n-w:], p.signature().snapshots()) {
			return fmt.Errorf("invalid memory loop slots")
		}
	} else if p.genericLoop() && p.Writable {
		if len(p.Records) != 0 || len(p.Callees) != 0 || len(p.Slots) < 2 || !scalarTypes(p.Slots[:len(p.Slots)-1]) {
			return fmt.Errorf("invalid mutable window loop")
		}
	} else if p.genericLoop() {
		// Every visit reads the same inputs, so any value can be one. The slots
		// that change between visits are scalars, strings, structs or slices that
		// the loop builds.
		results, slots := p.Results, p.Slots
		if p.WritableReceiver && len(p.Inputs) != 0 && len(results) != 0 && len(slots) != 0 && slots[len(slots)-1] == p.Inputs[0] {
			// The last slot carries the receiver from one visit to the next.
			results, slots = results[:len(results)-1], slots[:len(slots)-1]
		}
		if slices.ContainsFunc(slots, func(t string) bool { return !p.keptInLoop(t) }) ||
			slices.ContainsFunc(results, func(t string) bool { return !p.keptInLoop(t) && !isArray(t) }) {
			return fmt.Errorf("invalid generic loop boundary")
		}
	}
	if len(p.Results) == 0 && (p.Step != nil && !p.genericLoop() || p.Writable || p.WritableReceiver) || (p.Step == nil) != (len(p.Slots) == 0) {
		return fmt.Errorf("missing result or inconsistent loop slots")
	}
	if p.Recursive && !sliceTransformer(p) && !p.callsItself() {
		return fmt.Errorf("unsupported recursive function")
	}
	if p.Writable {
		// A writable function returns its Go result (if any), then the
		// final contents of the single borrowed slice.
		values, state := p.ValueResults()
		stateResult := len(p.Inputs) > 0 && state == p.Inputs[0] && scalarTypes(values)
		if p.Step != nil && !p.genericLoop() {
			// Preserve the legacy loop layouts until loop state is generalized.
			stateResult = stateResult && len(p.Inputs) > 0 && every(p.Inputs[1:], "int") &&
				(sliceTransformer(p) || slices.Equal(p.Results, []string{"bool", "[]uint64"}) ||
					slices.Equal(p.Results, []string{"int", "[]uint64"}) ||
					slices.Equal(p.Results, []string{"int", "bool", "[]uint64"}))
		}
		if (len(v.stack) > 1 && !v.stack[len(v.stack)-2].Writable) || !sliceWindowInputs(p.Inputs) || !stateResult {
			return fmt.Errorf("invalid writable function signature")
		}
	}
	if p.Writable && p.Step != nil {
		if len(p.Slots) < 2 || p.Slots[len(p.Slots)-1] != "[]uint64" {
			return fmt.Errorf("invalid writable memory slot")
		}
		indices := p.Slots[:len(p.Slots)-1]
		if threeCursorLoop(p) {
			indices = indices[2:]
		} else if nestedHeaders(p) {
			indices = indices[len(indices)-2:]
		}
		for _, s := range indices {
			if s != "int" && ((!number(s) && s != "bool") || nestedHeaders(p) || threeCursorLoop(p)) {
				return fmt.Errorf("unsupported writable loop slot")
			}
		}
	}
	for id, r := range p.Records {
		if err := v.charge(1+len(r.Fields), 0); err != nil {
			return err
		}
		if !strings.HasPrefix(id, "record:") || len(id) == len("record:") || r.Name != "" && !token.IsIdentifier(r.Name) {
			return fmt.Errorf("invalid record identity")
		}
		seen := map[string]bool{}
		for _, f := range r.Fields {
			if !token.IsIdentifier(f.Name) || f.Name != "_" && seen[f.Name] || !supportedValueType(p, f.Type) && !p.supportedList(f.Type) && !recordMap(p, f.Type) {
				return fmt.Errorf("invalid record field %q", f.Name)
			}
			seen[f.Name] = true
		}
		if prev, ok := v.records[id]; ok && (prev.Name != r.Name || prev.Pointer != r.Pointer || prev.Linked != r.Linked || prev.Variant != r.Variant || prev.Sealed != r.Sealed || prev.Trusted != r.Trusted || prev.Identity != r.Identity || prev.Message != r.Message || !slices.Equal(prev.Types, r.Types) || !slices.Equal(prev.Fields, r.Fields) || !slices.Equal(prev.Skipped, r.Skipped)) {
			return fmt.Errorf("inconsistent record schema %q", id)
		}
		v.records[id] = r
	}
	details, err := inspectRecords(p.Records)
	if err != nil {
		return err
	}
	if !p.readsLists() && slices.ContainsFunc(slices.Concat(p.Inputs, p.Results, p.Slots), func(t string) bool { return p.holds(t, isList) }) {
		return fmt.Errorf("slice in memory that the function may write")
	}
	if err := p.validateNewResults(); err != nil {
		return err
	}
	if p.ReturnsReceiver && (!p.WritableReceiver || len(p.Results) != 1) {
		return fmt.Errorf("invalid method that returns its receiver")
	}
	if err := p.validateSkipped(details); err != nil {
		return err
	}
	for i, sig := range [][]string{p.Inputs, p.Results, p.Slots} {
		for _, t := range sig {
			if t == errorFlag && (i == 1 || i == 2 && p.genericLoop()) {
				continue
			}
			if i == 2 && fixedSigned(t) && !p.genericLoop() {
				return fmt.Errorf("unsupported fixed-width signed loop slot")
			}
			if elem, ok := listElem(t); ok {
				if _, record := p.Records[elem]; i == 2 && !p.genericLoop() || !p.readsLists() || !record && elem != "string" && elem != "bool" && elem != dependencyFlag && !float(elem) {
					return fmt.Errorf("unsupported slice boundary %.32q", t)
				}
				continue
			}
			if key, elem, ok := mapType(t); ok {
				if i == 2 && !p.genericLoop() || !p.readsLists() || !mapKey(key) || !p.mapElement(elem) {
					return fmt.Errorf("unsupported map boundary %.32q", t)
				}
				continue
			}
			if isCollection(t) && t != "[]uint64" {
				if i == 2 && !p.genericLoop() || i == 1 && isSlice(t) && !p.Writable && !p.readsLists() || p.Step != nil && !p.genericLoop() {
					return fmt.Errorf("unsupported collection boundary %s", t)
				}
				continue
			}
			if !supportedValueType(p, t) {
				return fmt.Errorf("invalid type %.32q", t)
			}
		}
	}
	if p.ReadOnlyReceiver {
		if err := validateReadOnlyReceiver(p, details); err != nil {
			return err
		}
	}
	for i, q := range p.Callees {
		if err := v.program(q); err != nil {
			return fmt.Errorf("callee %d: %w", i, err)
		}
		if q.writerFault() && (!p.hasMemory() || !p.FailureState) {
			return fmt.Errorf("unhandled writer failure")
		}
		if q.WritableReceiver && !p.WritableReceiver && !p.localStructs() && !p.pointerCalls() {
			return fmt.Errorf("callee %d: only a writing method can call another", i)
		}
		if (q.ReadOnlyReceiver || q.WritableReceiver) && !p.localStructs() && !p.pointerCalls() && (!p.ReadOnlyReceiver && !p.WritableReceiver || q.Inputs[0] != p.Inputs[0]) {
			return fmt.Errorf("callee %d: incompatible read-only receiver", i)
		}
		if q.capabilities() == valueIR|loopControl && !q.scanLoopLayout(q.Slots) && !q.searchLoopLayout(q.Slots) && !q.byteLoopLayout(q.Slots) {
			return fmt.Errorf("callee %d: unsupported legacy loop budget", i)
		}
		if p.OwnFuel {
			continue // validateOwnFuel checks the calls.
		}
		if q.takesFuel() {
			if len(v.stack) != 1 || p.sharedCallee() != q || (p.capabilities()&^receiverReader != valueIR && p.capabilities() != branchStores && p.capabilities()&^receiverReader != explicitFuel|loopControl) {
				return fmt.Errorf("callee %d: incompatible shared budget", i)
			}
		} else if (p.genericLoop() || p.hasMemory()) && !p.allowsHelper(q) {
			return fmt.Errorf("callee %d: incompatible scalar or snapshot helper effects", i)
		}
		if p.Writable && !writableCallee(q) {
			return fmt.Errorf("callee %d: unsupported callee in writable function", i)
		}
	}
	if p.OwnFuel {
		if err := p.validateOwnFuel(); err != nil {
			return err
		}
	}
	b := bodyValidator{validation: v, p: p, details: details}
	if err := b.blocks(); err != nil {
		return err
	}
	if err := b.node(p.Entry, 0); err != nil {
		return fmt.Errorf("entry: %w", err)
	}
	if p.hasMemory() {
		if err := p.validateMemory(details); err != nil {
			return err
		}
	}
	if p.Step == nil && p.typedCollections() {
		if p.Writable && (!b.directStore || len(v.stack) > 1) {
			return fmt.Errorf("typed slice writers require direct stores in a root function")
		}
	}
	if !p.WritableReceiver {
		if err := make(checkedExpressions).path(p.Entry, requiresCheck); err != nil {
			return fmt.Errorf("entry: %w", err)
		}
	}
	if err := b.validatePointers(); err != nil {
		return err
	}
	if b.directStore {
		if err := validateDirectStores(p); err != nil {
			return err
		}
	}
	if p.Step != nil {
		if !b.enters {
			return fmt.Errorf("loop has no entry edge")
		}
		b.inStep = true
		if err := b.node(p.Step, 0); err != nil {
			return fmt.Errorf("step: %w", err)
		}
		if p.hasMemory() {
			if err := p.validatePartition(p.Step); err != nil {
				return err
			}
		}
		if p.genericLoop() && p.Writable && (!currentWindow(p.Entry, &Expr{Op: "arg", Type: "[]uint64"}) || !currentWindow(p.Step, &Expr{Op: "slot", Type: "[]uint64", ID: len(p.Slots) - 1})) {
			return fmt.Errorf("inconsistent mutable window")
		}
		if err := make(checkedExpressions).path(p.Step, requiresCheck); err != nil {
			return fmt.Errorf("step: %w", err)
		}
	}
	if p.WritableReceiver {
		if err := b.validateReceiverWrites(); err != nil {
			return err
		}
	}
	if p.pointerCalls() {
		if err := b.validatePointerCalls(); err != nil {
			return err
		}
	}
	if p.localStructs() {
		if err := b.validateLocalStructs(); err != nil {
			return err
		}
	}
	// The representations that these share with older proofs have no floats.
	if (p.Writable || p.HasUnwind() || p.HasMaps() || p.MapOrder) && p.usesFloats() {
		return fmt.Errorf("unsupported floating-point number beside slice writes, maps or recover")
	}
	if err := b.validateSteady(); err != nil {
		return err
	}
	if err := b.validateWorld(); err != nil {
		return err
	}
	if err := v.checkOwnedSlices(p); err != nil {
		return err
	}
	unknown := p.calculatesFloats() || p.floatOp(func(e *Expr) bool { return floatOrders(e.Op) })
	if unknown && p.readsUnknownBits(slices.Repeat([]bool{true}, len(p.Inputs))) {
		return fmt.Errorf("unsupported use of the bits of a floating-point number beside arithmetic, which does not say which NaN it returns")
	}
	if slices.Contains(b.used, false) {
		return fmt.Errorf("unreachable block")
	}
	if !p.genericLoop() && (p.FailureState || p.hasMemory() && slices.ContainsFunc(p.Callees, (*Program).snapshotResult)) {
		if summarizeEffects(p).MayPanic != p.FailureState {
			return fmt.Errorf("failure snapshots inconsistent with panic effect")
		}
	}
	return nil
}

type bodyValidator struct {
	reachesNext []bool
	params      []string
	used        []bool
	*validation
	p              *Program
	details        map[string]recordDetails
	inStep, enters bool
	directStore    bool
	facts          []errorFact // what the path to the replayed node says about errors
	nextSite       int
}

func (b *bodyValidator) node(n *Node, d int) error {
	if n == nil {
		return fmt.Errorf("missing node")
	}
	if err := b.charge(1, d); err != nil {
		return err
	}
	if n.Kind != "jump" && n.Target != 0 {
		return fmt.Errorf("unexpected jump target")
	}
	if b.p.HasUnwind() && (n.Kind == "panic" || len(n.Checks) != 0) {
		return fmt.Errorf("unwind outcomes must carry memory")
	}
	if len(n.ReceiverStores) != 0 && !b.p.capabilities().has(branchStores) && !b.p.capabilities().has(explicitFuel|receiverWriter) {
		return fmt.Errorf("node receiver stores require branch-local logging")
	}
	if (!b.p.FailureState && len(n.OnFailure) != 0) || (b.p.FailureState && (len(n.OnFailure) != len(n.Checks) || len(b.p.Results) < b.p.MemoryWidth())) {
		return fmt.Errorf("invalid failure snapshot count")
	}
	for i, e := range n.Checks {
		if b.p.FailureState {
			if err := b.values(n.OnFailure[i], b.p.signature().postState(), d+1); err != nil {
				return fmt.Errorf("failure snapshot %d: %w", i, err)
			}
		}
		if err := b.expr(e, "", d+1); err != nil {
			return fmt.Errorf("check %d: %w", i, err)
		}
		if e.Op == "call" && b.p.callee(e.ID).writerFault() && (n.Kind != "propagate" || i != len(n.Checks)-1) {
			return fmt.Errorf("writer failure must terminate its block")
		}
		if op := b.p.operation(e); op.site >= 0 {
			if op.site != b.nextSite {
				return fmt.Errorf("invalid effect site %d, want %d", op.site, b.nextSite)
			}
			b.nextSite++
		}
	}
	if n.Kind == "branch" {
		if len(n.Values) != 0 {
			return fmt.Errorf("branch may not return values")
		}
		if err := b.expr(n.Cond, "bool", d+1); err != nil {
			return err
		}
		if err := b.node(n.Yes, d+1); err != nil {
			return err
		}
		return b.node(n.No, d+1)
	}
	if n.Cond != nil || n.Yes != nil || n.No != nil {
		return fmt.Errorf("unexpected branch fields")
	}
	switch n.Kind {
	case "jump":
		if n.Target <= 0 || n.Target > len(b.reachesNext) {
			return fmt.Errorf("invalid jump target %d", n.Target)
		}
		b.used[n.Target-1] = true
		b.enters = b.enters || b.reachesNext[n.Target-1]
		return b.values(n.Values, b.p.Blocks[n.Target-1].Params, d+1)
	case "return":
		if b.p.HasUnwind() {
			if len(n.Values) != 4 || n.Values[0] == nil || n.Values[0].Op != "const" {
				return fmt.Errorf("missing unwind tag")
			}
			inactive := 1
			if n.Values[0].Value == "true" {
				inactive = 2
			}
			if e := n.Values[inactive]; e == nil || e.Op != "const" || e.Value != "0" {
				return fmt.Errorf("nonzero inactive unwind value")
			}
		}
		return b.values(n.Values, b.p.Results, d+1)
	case "next":
		if b.p.Step == nil {
			return fmt.Errorf("next outside loop")
		}
		b.enters = true
		return b.values(n.Values, b.p.Slots, d+1)
	case "nilFault":
		// A specialized writer has no normal exit. Its record snapshots
		// are failure data, never ordinary return values.
		p := b.p
		if len(b.stack) < 2 || n != p.Entry || p.capabilities() != valueIR || len(p.Callees) != 0 || len(p.TypeArgs) != 0 ||
			len(p.Inputs) == 0 || !b.details[p.Inputs[0]].snapshot || !p.writerShape(p.Inputs[0]) {
			return fmt.Errorf("invalid faulting writer")
		}
		for _, e := range n.Checks {
			if operationCheck(e) != checkInt {
				return fmt.Errorf("unexpected partial operation in faulting writer")
			}
		}
		return b.values(n.Values, p.Results, d+1)
	case "propagate":
		if !b.p.FailureState || len(n.Checks) == 0 {
			return fmt.Errorf("missing failure edge")
		}
		last := n.Checks[len(n.Checks)-1]
		if last.Op != "call" || !b.p.callee(last.ID).writerFault() {
			return fmt.Errorf("missing faulting writer")
		}
		// The partition determines which slots may share a projection.
		return b.values(n.Values, b.p.signature().postState(), d+1)
	case "panic":
		if b.p.FailureState {
			return b.values(n.Values, b.p.signature().postState(), d+1)
		}
		return b.values(n.Values, nil, d+1)
	default:
		return fmt.Errorf("unknown node %.32q", n.Kind)
	}
}

// A writable call can only receive a version of parameter zero's memory.
// The usual expression validation checks the types, signatures and indices.
func (b *bodyValidator) borrowedSlice(e *Expr) bool {
	if e == nil || e.Type != "[]uint64" {
		return false
	}
	switch e.Op {
	case "arg":
		return e.ID == 0
	case "slot":
		return b.inStep && e.ID == len(b.p.Slots)-1
	case "store", "call", "extract":
		// Stores and writable calls are checked recursively by expr. An
		// extract can only get a slice from a validated writable result.
		return true
	default:
		return false
	}
}

func (b *bodyValidator) values(es []*Expr, types []string, d int) error {
	if len(es) != len(types) {
		return fmt.Errorf("expected %d operands, got %d", len(types), len(es))
	}
	for i, e := range es {
		if err := b.expr(e, types[i], d); err != nil {
			return fmt.Errorf("operand %d: %w", i, err)
		}
	}
	return nil
}

func literalOK(t, s string, bits int) bool {
	if t == "string" {
		if len(s) > 2*maxIRSize {
			return false
		}
		raw, err := hex.DecodeString(s)
		return err == nil && hex.EncodeToString(raw) == s
	}
	if len(s) > 20 {
		return false
	}
	if width := signedWidth(t, bits); width != 0 {
		n, err := strconv.ParseInt(s, 10, width)
		return err == nil && strconv.FormatInt(n, 10) == s
	}
	if isSequence(t) || isMap(t) {
		return s == "[]"
	}
	switch t {
	case "bool", errorFlag, dependencyFlag:
		return s == "true" || s == "false"
	case zoneType:
		return s == "0" || s == "1" || s == "2"
	}
	width := max(unsignedWidth(t, bits), floatWidth(t))
	if width == 0 {
		return false
	}
	n, err := strconv.ParseUint(s, 10, width)
	return err == nil && strconv.FormatUint(n, 10) == s
}

func (b *bodyValidator) expr(e *Expr, want string, d int) error {
	if e == nil {
		return fmt.Errorf("missing expression")
	}
	if err := b.charge(1, d); err != nil {
		return err
	}
	if b.p.HasUnwind() {
		switch e.Op {
		case "arg", "const", "+", "-", "*", "==", "!=", "<", ">":
		default:
			return fmt.Errorf("invalid unwind expression")
		}
	}
	if want != "" && e.Type != want {
		return fmt.Errorf("expected %s, got %.32q", want, e.Type)
	}
	if e.Site < 0 || e.Site != 0 && !e.needsSite() {
		return fmt.Errorf("invalid effect site on %.32q", e.Op)
	}
	if e.Op != "const" && e.Op != "byte-table" && !isAnswer(e) && e.Op != sortedList && e.Op != paddedText && !sharedList(e) && e.Value != "" || e.Op != "param" && e.Op != "arg" && e.Op != "slot" && e.Op != "call" && e.Op != "field" && e.Op != "extract" && e.Op != sortedList && e.Op != paddedText && (e.Op != worldOp && e.Op != steadyOp && !isAnswer(e) || e.ID < 0) && e.ID != 0 {
		return fmt.Errorf("unexpected expression metadata on %.32q", e.Op)
	}
	t := e.Type
	var args []string
	switch e.Op {
	case "arg", "slot", "param":
		types := b.p.Inputs
		if e.Op == "param" {
			types = b.params
		}
		if e.Op == "slot" {
			if !b.inStep {
				return fmt.Errorf("loop slot in entry")
			}
			types = b.p.Slots
		}
		if e.ID < 0 || e.ID >= len(types) || types[e.ID] != t {
			return fmt.Errorf("invalid %s %d", e.Op, e.ID)
		}
	case "const":
		if t == "string" {
			if err := b.charge(len(e.Value)/2, d); err != nil {
				return err
			}
		}
		if !literalOK(t, e.Value, b.p.Bits) && !(b.p.Records[t].Linked && e.Value == "nil") {
			return fmt.Errorf("invalid %.32q constant %.24q", t, e.Value)
		}
	case "call":
		if !(e.ID == selfCallee && b.p.Recursive) && (e.ID < 0 || e.ID >= len(b.p.Callees)) {
			return fmt.Errorf("invalid callee %d", e.ID)
		}
		q := b.p.callee(e.ID)
		if q.ReadOnlyReceiver && !b.p.WritableReceiver && !b.p.localStructs() && !b.p.pointerCalls() && (len(e.Args) == 0 || e.Args[0] == nil || e.Args[0].Op != "arg" || e.Args[0].ID != 0) {
			return fmt.Errorf("read-only callee must use the original receiver")
		}
		if q.Writable && (len(e.Args) == 0 || !b.borrowedSlice(e.Args[0])) {
			return fmt.Errorf("writable callee must borrow the caller's first parameter")
		}
		if len(q.Results) != 1 {
			t = "tuple"
		} else {
			t = q.Results[0]
			if t == "[]uint64" && (b.p.Writable || q.Writable) && !(b.p.Writable && sliceTransformer(q)) {
				return fmt.Errorf("unsupported slice result")
			}
		}
		args = q.Inputs
	case "struct":
		r, ok := b.p.Records[t]
		if !ok {
			return fmt.Errorf("unknown record type")
		}
		if r.Linked && (len(e.Args) == 0 || !reflect.DeepEqual(e.Args[0], boolLiteral(true))) {
			return fmt.Errorf("a node behind a pointer that may be nil")
		}
		for _, f := range b.p.fields(t) {
			args = append(args, f.Type)
		}
	case "field":
		if len(e.Args) != 1 || e.Args[0] == nil {
			return fmt.Errorf("expected record operand")
		}
		id := e.Args[0].Type
		fields := b.p.fields(id)
		if e.ID < 0 || e.ID >= len(fields) {
			return fmt.Errorf("invalid field index")
		}
		t = fields[e.ID].Type
		args = []string{id}
	case "extract":
		if len(e.Args) != 1 || e.Args[0] == nil || e.Args[0].Op != "call" {
			return fmt.Errorf("expected a tuple call")
		}
		id := e.Args[0].ID
		if (id != selfCallee || !b.p.callsItself()) && (id < 0 || id >= len(b.p.Callees)) {
			return fmt.Errorf("invalid tuple callee")
		}
		results := b.p.callee(id).Results
		if len(results) < 2 || e.ID < 0 || e.ID >= len(results) {
			return fmt.Errorf("invalid result index")
		}
		if slices.Contains(b.p.callee(id).NilResults, e.ID) && !b.p.localStructs() {
			return refusal{fmt.Errorf("struct that may be nil used outside a local struct"), errBorrow}
		}
		t = results[e.ID]
		args = []string{"tuple"}
	case "zero-array":
		c, ok := collectionType(t)
		if !ok || c.length < 0 || b.p.Step != nil && !b.p.genericLoop() {
			return fmt.Errorf("invalid zero array")
		}
		if err := b.charge(c.length, d); err != nil {
			return err
		}
	case "decode-rune", "next-offset":
		t = "int32"
		if e.Op == "next-offset" {
			t = "int"
		}
		args = []string{"string", "int"}
	case "make":
		if !isSequence(t) {
			return fmt.Errorf("make of %.32q", t)
		}
		args = []string{"int", "int"}
	case "list":
		if !isSequence(t) || len(e.Args) == 0 {
			return fmt.Errorf("invalid slice literal")
		}
		args = slices.Repeat([]string{sequenceElem(t)}, len(e.Args))
	case "put":
		if !isSequence(t) {
			return fmt.Errorf("store in %.32q", t)
		}
		args = []string{t, "int", sequenceElem(t)}
	case sortedList:
		// The elements that the comparison gets are the only parameters.
		if b.p.Step != nil || len(e.Args) == 0 {
			return fmt.Errorf("sort in an unsupported place")
		}
		if err := b.p.checkSort(e); err != nil {
			return err
		}
		old := b.params
		defer func() { b.params = old }()
		b.params = []string{sequenceElem(t), sequenceElem(t)}
		args = []string{t}
		if sorters[e.Value].compares() {
			args = append(args, b.p.callee(e.ID).Inputs...)
		}
	case "append":
		if !isSequence(t) {
			return fmt.Errorf("append to %.32q", t)
		}
		args = []string{t, t}
	case worldOp:
		t, args = "string", []string{"string"}
	case steadyOp:
		t, args = "string", slices.Repeat([]string{"string"}, steadyInputs(e.ID))
	case answerOp, timePartOp:
		if !b.p.answerType(t) || e.Value == "" || e.Op == timePartOp && !(t == "uint64" || t == "int64" && e.ID > 0) {
			return fmt.Errorf("invalid answer")
		}
		args = []string{"string"}
	case "index-byte", "count-byte":
		t, args = "int", []string{"string", "uint8"}
	case zoneOffset, zoneShift:
		t, args = "int64", []string{locationWord, "int64"}
	case textSearch:
		if len(e.Args) != 2 || !longerText(e.Args[1]) && !variableText(e.Args[1]) {
			return fmt.Errorf("search for a constant text of less than two bytes")
		}
		t, args = "int", []string{"string", "string"}
	case digestOp:
		if b.p.Erased&erasedDigest == 0 {
			return fmt.Errorf("checksum without its assumption")
		}
		t, args = digestArray, []string{"string"}
	case arrayBytes:
		if len(e.Args) != 1 || e.Args[0] == nil || !holdsBytes(e.Args[0].Type) {
			return fmt.Errorf("bytes of a value that is not an array of bytes")
		}
		t, args = "string", []string{e.Args[0].Type}
	case decimalText, paddedText:
		if len(e.Args) != 1 || e.Args[0] == nil || goInteger(e.Args[0].Type, b.p.Bits).width == 0 {
			return fmt.Errorf("text of a value that is not a whole number")
		}
		if b.p.Erased&erasedFormat == 0 {
			return fmt.Errorf("text of a number without its assumption")
		}
		if e.Op == paddedText && (b.p.Erased&erasedPadding == 0 || paddings[e.Value] == "" || e.ID < 1 || e.ID > maxPadding) {
			return fmt.Errorf("invalid width of a number")
		}
		t, args = "string", []string{e.Args[0].Type}
	case "concat":
		t, args = "string", []string{"string", "string"}
	case "byte-copy":
		switch t {
		case "string":
			args = []string{"[]uint8"}
		case "[]uint8":
			args = []string{"string"}
		default:
			return fmt.Errorf("invalid byte conversion")
		}
	case "substring":
		if b.p.Step != nil && !b.p.genericLoop() {
			return fmt.Errorf("substring requires acyclic control flow")
		}
		if t != "string" && !isSequence(t) {
			return fmt.Errorf("substring of %.32q", t)
		}
		args = []string{t, "int", "int"}
	case "len", "read", "store":
		if len(e.Args) == 0 || e.Args[0] == nil {
			return fmt.Errorf("missing collection operand")
		}
		container := e.Args[0].Type
		if isMap(container) && e.Op == "len" {
			t, args = "int", []string{container}
			break
		}
		if elem, ok := listElem(container); ok {
			// The boundary check admits these slices only as stable inputs, and
			// checkOwnedSlices checks those that the function makes.
			switch e.Op {
			case "len":
				t, args = "int", []string{container}
			case "read":
				t, args = elem, []string{container, "int"}
			default:
				return fmt.Errorf("store in read-only slice")
			}
			break
		}
		c, ok := collectionType(container)
		if !ok || b.p.Step != nil && container != "[]uint64" && !b.p.genericLoop() {
			return fmt.Errorf("invalid collection operand %.32q", container)
		}
		switch e.Op {
		case "len":
			t, args = "int", []string{container}
		case "read":
			t, args = c.elem, []string{container, "int"}
		case "store":
			if c.length < 0 {
				if !b.p.Writable || container != b.p.Inputs[0] {
					return fmt.Errorf("store in read-only function")
				}
				b.directStore = b.p.Step == nil
			}
			t, args = container, []string{container, "int", c.elem}
		}
	case "!":
		t = "bool"
		args = []string{"bool"}
	case "map-entry":
		key, elem, ok := mapType(t)
		if !ok || !mapKey(key) || !b.p.mapElement(elem) {
			return fmt.Errorf("invalid map entry of type %.32q", t)
		}
		args = []string{key, elem, t}
	case "map-delete":
		key, _, ok := mapType(t)
		if !ok || !mapKey(key) {
			return fmt.Errorf("invalid deletion from %.32q", t)
		}
		args = []string{t, key}
	case mapUnion:
		key, elem, ok := mapType(t)
		if !ok || !mapKey(key) || !b.p.mapElement(elem) || b.p.mapSlices(t) {
			return fmt.Errorf("invalid copy of a map of type %.32q", t)
		}
		args = []string{t, t}
	case mapList, mapValues:
		if len(e.Args) != 1 || e.Args[0] == nil {
			return fmt.Errorf("expected a map")
		}
		key, elem, ok := mapType(e.Args[0].Type)
		if e.Op == mapList {
			elem = key
		}
		if !ok || !mapKey(key) || b.p.elementSlices(elem) {
			return fmt.Errorf("invalid list from %.32q", e.Args[0].Type)
		}
		if t = "[]" + elem; !isSequence(t) {
			return fmt.Errorf("invalid list from %.32q", e.Args[0].Type)
		}
		args = []string{e.Args[0].Type}
	case "map-key":
		if len(e.Args) != 2 || e.Args[0] == nil {
			return fmt.Errorf("expected a map and a position")
		}
		key, _, ok := mapType(e.Args[0].Type)
		// Only the loader sees how often a run goes over a map.
		if m := b.p.nilItemsOf(e.Args[0]); !ok || m.Op != "const" && (m.Op != "arg" || !slices.Contains(b.p.MapVisits, m.ID)) {
			return fmt.Errorf("invalid visit of %.32q", e.Args[0].Type)
		}
		t, args = key, []string{e.Args[0].Type, "int"}
	case "map-get", "map-has":
		if len(e.Args) != 2 || e.Args[0] == nil {
			return fmt.Errorf("expected a map and a key")
		}
		key, elem, ok := mapType(e.Args[0].Type)
		if !ok {
			return fmt.Errorf("invalid map operand %.32q", e.Args[0].Type)
		}
		if t = elem; e.Op == "map-has" {
			t = "bool"
		}
		args = []string{e.Args[0].Type, key}
	case "byte-table":
		if len(e.Value) != 512 {
			return fmt.Errorf("expected a 256-byte table")
		}
		if _, err := hex.DecodeString(e.Value); err != nil {
			return err
		}
		t, args = "uint8", []string{"uint8"}
	case "float-negate":
		if !float(t) {
			return fmt.Errorf("expected floating-point negation")
		}
		args = []string{t}
	case "float-floor", "float-ceil", "float-trunc", "float-round":
		if t != "float64" {
			return fmt.Errorf("expected a float64 whole number")
		}
		args = []string{t}
	case "float-add", "float-sub", "float-mul", "float-div", "float-min", "float-max":
		if !float(t) {
			return fmt.Errorf("expected floating-point arithmetic")
		}
		args = []string{t, t}
	case "truncate":
		if len(e.Args) != 1 || e.Args[0] == nil || !truncates(e.Args[0].Type, t, b.p.Bits) {
			return fmt.Errorf("unsupported conversion of a floating-point number")
		}
		args = []string{e.Args[0].Type}
	case "float-bits":
		if len(e.Args) != 1 || e.Args[0] == nil || !float(e.Args[0].Type) && !float(t) || floatCarrier(t) == "" || floatCarrier(t) != floatCarrier(e.Args[0].Type) {
			return fmt.Errorf("invalid floating-point bit cast")
		}
		args = []string{e.Args[0].Type}
	case "lookup":
		// A key, the pairs that it is compared with in order, and the result
		// for any other key. Everything except the key is constant.
		if len(e.Args) < 4 || len(e.Args)%2 != 0 || e.Args[0] == nil {
			return fmt.Errorf("invalid lookup")
		}
		key := e.Args[0].Type
		if !scalarType(key) && key != "string" || float(key) || !observable(t) && t != "string" {
			return fmt.Errorf("invalid lookup type %.32q to %.32q", key, t)
		}
		args = append(args, key)
		for i, x := range e.Args[1:] {
			if x == nil || x.Op != "const" {
				return fmt.Errorf("lookup needs constant keys and values")
			}
			if i%2 == 0 && i+2 < len(e.Args) {
				args = append(args, key)
			} else {
				args = append(args, t)
			}
		}
	case "complement":
		if !number(t) {
			return fmt.Errorf("expected integer complement")
		}
		args = []string{t}
	case "convert":
		if len(e.Args) != 1 || e.Args[0] == nil || !integerConversion(e.Args[0].Type, t, b.p.Bits) && !convertsToFloat(e.Args[0].Type, t, b.p.Bits) {
			return fmt.Errorf("unsupported numeric conversion")
		}
		args = []string{e.Args[0].Type}
	case "<<", ">>":
		if !number(t) || len(e.Args) != 2 || e.Args[1] == nil ||
			!number(e.Args[1].Type) {
			return fmt.Errorf("invalid shift")
		}
		args = []string{t, e.Args[1].Type}
	case "+", "-", "*", "/", "%", "&", "|", "^", "&^", "min", "max":
		if !number(t) {
			return fmt.Errorf("invalid arithmetic type %.32q", t)
		}
		args = []string{t, t}
	case "==", "!=", "<", "<=", ">", ">=":
		if len(e.Args) != 2 || e.Args[0] == nil {
			return fmt.Errorf("missing comparison operands")
		}
		a := e.Args[0].Type
		equality := e.Op == "==" || e.Op == "!="
		nilError := (a == errorFlag || a == dependencyFlag) && slices.ContainsFunc(e.Args, func(x *Expr) bool { return x != nil && x.Op == "const" && x.Value == "false" })
		if !number(a) && !float(a) && a != "string" && !(equality && (nilError || a == "bool" || a == zoneType || isArray(a) || b.details[a].comparable)) {
			return fmt.Errorf("invalid comparison type %.32q", a)
		}
		t = "bool"
		if e.Type == errorFlag && e.Op == "!=" && number(a) {
			t = errorFlag // An error that was an integer inside the unit.
		}
		args = []string{a, a}
	default:
		return fmt.Errorf("unknown operation %.32q", e.Op)
	}
	if t != e.Type {
		return fmt.Errorf("%s must produce %s", e.Op, t)
	}
	if err := b.values(e.Args, args, d+1); err != nil {
		return err
	}
	// This adapter cannot expose partial writes on a divisor fault.
	// Any nonzero constant is safe, including -1 at MinInt.
	if b.p.Writable && b.p.Step != nil && t == "int" && e.Op == "/" && divisionCheck(e) {
		return fmt.Errorf("signed division needs a nonzero constant divisor")
	}
	return nil
}
