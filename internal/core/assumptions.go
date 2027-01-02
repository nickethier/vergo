package core

import (
	"fmt"
	"iter"
	"maps"
	"slices"
	"strings"
)

const (
	MapOrderKey                   = "map_order"
	MapOrderAssumption            = "The final Boolean input is a synthetic witness selecting which map key to try first. Quantify over both orders for a guarantee about Go. Local allocation succeeds."
	MapOrdersKey                  = "map_orders"
	MapOrdersAssumption           = "The trailing inputs are synthetic witnesses, one per dynamic traversal of a stable local map, in execution order. The render interface records their number as map_traversals and the key count as map_keys. Each witness selects one of the orders of the keys, numbered lexicographically from 0. A Boolean witness selects the last order when true. A byte witness above the last order number selects the last order, so every witness value is admissible. Quantify over every witness for a guarantee about Go. Local allocation succeeds."
	WritableReceiverAssumptionKey = "writable_receiver"
	WritableReceiverAssumption    = "The writable receiver must be non-nil and exclusively accessible for the duration of the call. The result models its final contents."
	BorrowedStructAssumptionKey   = "borrowed_struct"
	BorrowedStructAssumption      = "The first argument must be a non-nil pointer, and nothing else may read or change its struct during the call. If the function changes the struct, the result models its final contents."
	ReadOnlyReceiverAssumptionKey = "read_only_receiver"
	ReadOnlyReceiverAssumption    = "The read-only receiver must be non-nil, with stable contents for the duration of the call."
)

// What a function does with Go code that Vergo trusts instead of translating.
const (
	variableTextTrust = " searches a string for a text that is not a constant with strings.Index, whose code depends on the processor and is partly written in assembly. Vergo did not translate it. It assumes that it returns the first position of the text, or -1. An empty text is at position 0."
	textSearchTrust   = " searches a string for a fixed text of two or more bytes with strings.Index, whose code depends on the processor and is partly written in assembly. Vergo did not translate it. It assumes that it returns the first position of the text, or -1."
	searchTrust       = " searches a string with IndexByteString or CountString of internal/bytealg, which Go writes in assembly for most platforms. Vergo did not translate them. It assumes that they return the first position of the byte, or -1, and the number of times it occurs."
	cloneTrust        = " calls maps.Clone, whose code is part of Go's runtime. Vergo did not translate it. It assumes that it returns a new map with the same entries, or nil for nil."
	readAllTrust      = " calls io.ReadAll on a bytes.Reader or a strings.Reader. Vergo did not translate its code. It assumes that it returns all bytes that the reader has left, and no error."
	sliceTrust        = " uses slices.Insert, slices.Compact or slices.CompactFunc. Vergo did not translate their code, which depends on the capacity of a slice. It checked that the code is the known one, and used shorter code instead. It assumes that both give the same result."
	setTrust          = " calls IndexAny, LastIndexAny or ContainsAny of package strings or bytes. Vergo did not translate their code, which uses assembly and tables of bits. It assumes that they return what a plain loop over the characters returns: the first or last position of a character that is in the set."
	compareTrust      = " compares two strings with strings.Compare. Vergo did not translate its code, which is assembly on most platforms. It assumes that the result is -1, 0 or 1 in the order of the operators < and ==."
	printingTrust     = " prints a value whose type Vergo does not know. It assumes that the String, Error, GoString or Format method of such a value returns and changes nothing."
	errorfTrust       = " assumes fmt.Errorf returns a non-nil error and changes nothing. Vergo checked that no argument has a formatting method that could do more."
	sprintfTrust      = " uses fmt.Sprintf only for the text of an error or a panic. Vergo assumes that it returns and changes nothing. Vergo checked that no argument has a formatting method that could do more."
	numErrorTrust     = " puts an error of strconv into the message of fmt.Errorf. Vergo assumes that the Error method of strconv.NumError always returns and changes nothing, and that nothing replaces strconv.ErrSyntax or strconv.ErrRange."
	readLimitedTrust  = " calls io.ReadAll on an io.LimitedReader, such as the result of io.LimitReader, that reads from a bytes.Reader or a strings.Reader. Vergo did not translate its code. It assumes that it returns as many bytes as the limit allows, or all that the reader has left, and no error."
	readStructTrust   = " calls binary.Read for a struct. Vergo did not translate its code, which finds the fields when the program runs. It assumes that it reads as many bytes as the fields need and sets the fields in their order, or returns the error of io.ReadFull and sets nothing."
)

// RuleAssumptions collects what the proofs of Go rules assume, for people. It
// leaves out lines about one input or one call, which only tools need, but
// never the Go code that Vergo trusts instead of translating.
type RuleAssumptions struct {
	lines, variables []string
	skipped          []string // structs with fields that have no model
	calls            []string // to unknown code
	nonNil           bool     // inputs with such code are not nil
}

// Add takes the assumptions of a rule and the package variables that it reads.
// The rule is named as in the paths of its assumptions, such as pkg.RuleX.
func (r *RuleAssumptions) Add(rule string, assumptions, variables []string) {
	for _, a := range assumptions {
		if strings.HasPrefix(a, rule) {
			a = trustedCode(a)
		}
		if calls, inputs, ok := parseUnknownCalls(a); ok {
			r.calls, r.nonNil = append(r.calls, calls...), r.nonNil || inputs
			continue
		}
		if name, _, ok := strings.Cut(a, skippedFieldsText); ok && !slices.Contains(r.skipped, name) {
			r.skipped = append(r.skipped, name)
		}
		if a != "" && !slices.Contains(r.lines, a) {
			r.lines = append(r.lines, a)
		}
	}
	r.variables = append(r.variables, variables...)
}

// Lines returns one line for each assumption, and a single one, at the end, for
// all structs with fields that the code never reads. Those say the least, and
// one message of a protobuf package alone brings several.
func (r *RuleAssumptions) Lines() []string {
	lines := r.Full()
	if len(r.skipped) < 2 {
		return lines
	}
	lines = slices.DeleteFunc(lines, func(a string) bool { return strings.Contains(a, skippedFieldsText) })
	return append(lines, fmt.Sprintf("The code never reads some fields of these structs: %s. The proofs say nothing about what is in them. vergo verify -assumptions lists the fields.", strings.Join(shortNames(r.skipped), ", ")))
}

// shortNames sorts the names of Go types and leaves out the directories of
// their packages, unless two of them would then look the same.
func shortNames(names []string) []string {
	short, count := make([]string, len(names)), map[string]int{}
	for i, name := range names {
		short[i] = name
		// The name of a generic type can hold other paths.
		if !strings.ContainsAny(name, "[{") {
			short[i] = name[strings.LastIndexByte(name, '/')+1:]
		}
		count[short[i]]++
	}
	unnamed := 0
	out := []string{}
	for i, name := range names {
		switch {
		case strings.HasPrefix(name, "struct{"):
			unnamed++ // Its name is its whole declaration.
		case count[short[i]] > 1:
			out = append(out, name)
		default:
			out = append(out, short[i])
		}
	}
	slices.Sort(out)
	switch {
	case unnamed == 1:
		out = append(out, "an unnamed struct")
	case unnamed > 1:
		out = append(out, fmt.Sprintf("%d unnamed structs", unnamed))
	}
	return out
}

// Full returns one line for each assumption.
func (r *RuleAssumptions) Full() []string {
	lines := slices.Clone(r.lines)
	if text := unknownCallsAssumption(slices.Compact(slices.Sorted(slices.Values(r.calls))), r.nonNil); text != "" {
		if slices.ContainsFunc(r.calls, func(c string) bool { return strings.TrimSuffix(c, steadyMark) == addressQuestions["vergoIsIPv4"] }) {
			text += " Separate proofs support this for netip.ParseAddr and Addr.Is4. The one for ParseAddr is about Go's own code with a few small changes."
		}
		lines = append(lines, text)
	}
	if len(r.variables) == 0 {
		return lines
	}
	names := slices.Compact(slices.Sorted(slices.Values(r.variables)))
	return append(lines, fmt.Sprintf("These package variables keep the values that they get when the program starts: %s. Vergo checked the Go code of their package, and looked for changes in the other packages that the checked code needs. A package that it does not need, code that gets one of their lists from a function or a struct, or a linker flag, could still change them.", strings.Join(names, ", ")))
}

// trustedCode restates an assumption about trusted Go code without the path of
// the function that uses it. It returns "" for any other assumption.
func trustedCode(assumption string) string {
	switch {
	case strings.HasSuffix(assumption, ComparableErrorsAssumption):
		return ComparableErrorsAssumption
	case strings.HasSuffix(assumption, textSearchTrust):
		return "strings.Index returns the first position of a text, or -1. Vergo did not translate its code, which is partly written in assembly. A separate proof covers Go's own code for processors without that assembly, not the assembly itself."
	case strings.HasSuffix(assumption, searchTrust):
		return "Go's searches for one byte in a string return its first position, or -1, and the number of times it occurs. Vergo did not translate them, because Go writes them in assembly for most platforms. Separate proofs cover Go's own code for the others, not the assembly itself."
	case strings.HasSuffix(assumption, errorfTrust):
		return "fmt.Errorf returns a non-nil error and changes nothing."
	case strings.HasSuffix(assumption, sprintfTrust):
		return "fmt.Sprintf returns and changes nothing. Vergo assumes this only for the text of an error or a panic."
	case strings.HasSuffix(assumption, sortTrust):
		return "Go's sort functions, such as slices.Sort and sort.Slice, keep the elements of a slice and put them in the order of the comparison. Vergo did not translate them. It assumes nothing about the order of elements that compare as equal, unless the function documents that it keeps their order. Separate proofs of Go's own code support this for slices.Sort, slices.SortFunc and slices.SortStableFunc. A test shows that sort.Slice and sort.SliceStable run the same code."
	case strings.HasSuffix(assumption, cloneTrust):
		return "maps.Clone returns a new map with the same entries, or nil for nil. Vergo did not translate it, because its code is part of Go's runtime."
	case strings.HasSuffix(assumption, readAllTrust):
		return "io.ReadAll on a bytes.Reader or a strings.Reader returns all bytes that the reader has left, and no error. Vergo did not translate its code. Separate proofs support this. They are about Go's own code with a few small changes."
	case strings.HasSuffix(assumption, logTrust):
		return "A call that writes to a log, such as log.Printf or slog.Info, returns and changes nothing that the checked code uses."
	case strings.HasSuffix(assumption, variableTextTrust):
		return "strings.Index returns the first position of a text, or -1, also for a text that is not a constant. Vergo did not translate its code, which is partly written in assembly. A separate proof covers Go's own code for processors without that assembly, not the assembly itself."
	case strings.HasSuffix(assumption, compareTrust):
		return "strings.Compare returns -1, 0 or 1 in the order of the operators < and ==. Vergo did not translate its code, which is assembly on all common processors. Tests compare it with Go. A separate proof covers the plain Go version in Go's source, not the assembly itself."
	case strings.HasSuffix(assumption, setTrust):
		return "IndexAny, LastIndexAny and ContainsAny of packages strings and bytes find the first or last character that is in the set, as a plain loop does. Vergo did not translate their code, which uses assembly and tables of bits. Tests compare the loop with Go."
	case strings.HasSuffix(assumption, readLimitedTrust):
		return "io.ReadAll on an io.LimitedReader that reads from a bytes.Reader or a strings.Reader returns as many bytes as the limit allows, or all that the reader has left, and no error. Vergo did not translate its code. Separate proofs support this. They are about Go's own code with a few small changes."
	case strings.HasSuffix(assumption, readStructTrust):
		return "binary.Read for a struct reads as many bytes as the fields need and sets the fields in their order, or returns the error of io.ReadFull and sets nothing. Vergo did not translate its code."
	case strings.HasSuffix(assumption, sliceTrust):
		return "slices.Insert, slices.Compact and slices.CompactFunc do what Go documents. Vergo did not translate their code, which depends on the capacity of a slice. It used shorter code instead. Separate proofs show that Go's own code, with a few small changes, and the shorter code give the same result."
	case strings.HasSuffix(assumption, printingTrust):
		return "Printing a value from code that Vergo did not see is harmless: the String, Error, GoString or Format method of the value returns and changes nothing."
	case strings.HasSuffix(assumption, FormattedText):
		return FormattedText + " A separate proof supports this for whole numbers" + numberProof
	case strings.HasSuffix(assumption, PaddedText):
		return PaddedText + " A separate proof supports this" + numberProof
	case strings.HasSuffix(assumption, ErrorText):
		return ErrorText + " A test shows that Go runs the same code for both."
	case strings.HasSuffix(assumption, DigestText):
		return "T" + DigestText[1:] + " Vergo did not translate the code, which is assembly on most platforms. A separate proof covers Go's own Go code with a few small changes, not the assembly."
	case strings.HasSuffix(assumption, numErrorTrust):
		return "The Error method of strconv.NumError always returns and changes nothing, and nothing replaces strconv.ErrSyntax or strconv.ErrRange. A separate proof covers strconv.Quote, and a test shows that the rest of that method only joins texts."
	}
	return ""
}

// numberProof says what the library proof fmt-number is about.
const numberProof = ". It is about Go's own code with a few small changes, and starts where fmt has read the format and the type of the number."

// BoundaryDomain preserves the public discovery flags. The IR and the
// proof receipt project them independently so mismatches remain detectable.
type BoundaryDomain struct {
	Unwind            bool `json:"unwind,omitempty"`
	MapOrder          bool `json:"map_order,omitempty"`
	MapTraversals     int  `json:"map_traversals,omitempty"`
	MapKeys           int  `json:"map_keys,omitempty"`
	MemoryRoots       int  `json:"memory_roots,omitempty"`
	MemoryTriple      bool `json:"memory_triple,omitempty"`
	MemoryPair        bool `json:"memory_pair,omitempty"`
	WritableReceiver  bool `json:"writable_receiver,omitempty"`
	ReadOnlyReceiver  bool `json:"read_only_receiver,omitempty"`
	BorrowedStruct    bool `json:"borrowed_struct,omitempty"`
	NewStructs        bool `json:"new_structs,omitempty"`
	NilResults        bool `json:"nil_results,omitempty"`
	ReturnsReceiver   bool `json:"returns_receiver,omitempty"`
	PointerValues     bool `json:"pointer_values,omitempty"`
	LinkedValues      bool `json:"linked_values,omitempty"`
	InterfaceValues   bool `json:"interface_values,omitempty"`
	SealedInterfaces  bool `json:"sealed_interfaces,omitempty"`
	TrustedInterfaces bool `json:"trusted_interfaces,omitempty"`
	ErrorValues       bool `json:"error_values,omitempty"`
	ComparableErrors  bool `json:"comparable_errors,omitempty"`
	ErrorTexts        bool `json:"error_texts,omitempty"`
	NilLists          bool `json:"nil_lists,omitempty"`
	FreeLocks         bool `json:"free_locks,omitempty"`
}

func (p *Program) BoundaryDomain() BoundaryDomain {
	return BoundaryDomain{
		Unwind: p.HasUnwind(), MapOrder: p.MapOrder, MapTraversals: p.MapTraversals, MapKeys: p.MapKeys,
		MemoryRoots: p.memoryRoots(), MemoryTriple: p.HasMemoryTriple(), MemoryPair: p.HasMemoryPair(),
		WritableReceiver: p.WritableReceiver && !p.borrowsStruct(), ReadOnlyReceiver: p.ReadOnlyReceiver && !p.borrowsStruct(), BorrowedStruct: p.borrowsStruct(),
		NewStructs: len(p.NewResults) != 0 && len(p.NilResults) == 0, NilResults: len(p.NilResults) != 0,
		ReturnsReceiver: p.ReturnsReceiver, PointerValues: p.pointerValues(), LinkedValues: p.linkedValues(), InterfaceValues: p.hasVariants(), SealedInterfaces: p.hasSealed(false), TrustedInterfaces: p.hasSealed(true), ErrorValues: p.hasErrors(), ErrorTexts: p.hasErrorTexts(), ComparableErrors: p.comparesErrors(), NilLists: p.hasNilPairs(), FreeLocks: p.takesLocks(),
	}
}

func (r RenderInterface) BoundaryDomain() BoundaryDomain {
	return BoundaryDomain{
		Unwind: r.Adapter == UnwindAdapter, MapOrder: r.MapOrder, MapTraversals: r.MapTraversals, MapKeys: r.MapKeys,
		MemoryRoots: r.MemoryRoots, MemoryTriple: r.MemoryTriple, MemoryPair: r.MemoryPair,
		WritableReceiver: r.WritableReceiver && !r.borrowsStruct(), ReadOnlyReceiver: r.ReadOnlyReceiver && !r.borrowsStruct(), BorrowedStruct: r.borrowsStruct(),
		NewStructs: len(r.NewResults) != 0 && len(r.NilResults) == 0, NilResults: len(r.NilResults) != 0,
		ReturnsReceiver: r.ReturnsReceiver, PointerValues: r.PointerValues, LinkedValues: r.LinkedValues, InterfaceValues: r.InterfaceValues, SealedInterfaces: r.SealedInterfaces, TrustedInterfaces: r.TrustedInterfaces, ErrorValues: r.ErrorValues, ErrorTexts: r.ErrorTexts, ComparableErrors: r.ComparableErrors, NilLists: r.NilLists, FreeLocks: r.FreeLocks,
	}
}

// borrowsStruct reports whether p is an ordinary function whose first argument
// is modeled like the receiver of a method.
func (p *Program) borrowsStruct() bool {
	return p.receiverMethod() && !strings.Contains(p.Function, ".")
}

func (r RenderInterface) borrowsStruct() bool {
	return (r.ReadOnlyReceiver || r.WritableReceiver) && !strings.Contains(r.Function, ".")
}

type boundaryRule struct {
	key, text string
	applies   bool
}

// Keep historical receipt keys and the display order used by scan and add.
func (d BoundaryDomain) rules() []boundaryRule {
	return []boundaryRule{
		{UnwindKey, UnwindAssumption, d.Unwind},
		{MapOrderKey, MapOrderAssumption, d.MapOrder && d.MapTraversals == 0},
		{MapOrdersKey, MapOrdersAssumption, d.MapOrder && d.MapTraversals != 0},
		{MemoryRootsAssumptionKey, MemoryRootsAssumption, d.MemoryRoots > 0},
		{MemoryTripleAssumptionKey, MemoryTripleAssumption, d.MemoryTriple},
		{MemoryPairAssumptionKey, MemoryPairAssumption, d.MemoryPair},
		{WritableReceiverAssumptionKey, WritableReceiverAssumption, d.WritableReceiver},
		{ReadOnlyReceiverAssumptionKey, ReadOnlyReceiverAssumption, d.ReadOnlyReceiver},
		{BorrowedStructAssumptionKey, BorrowedStructAssumption, d.BorrowedStruct},
		{NewStructsAssumptionKey, NewStructsAssumption, d.NewStructs},
		{NilResultsAssumptionKey, NilResultsAssumption, d.NilResults},
		{ReturnsReceiverAssumptionKey, ReturnsReceiverAssumption, d.ReturnsReceiver},
		{PointerValuesAssumptionKey, PointerValuesAssumption, d.PointerValues},
		{LinkedValuesAssumptionKey, LinkedValuesAssumption, d.LinkedValues},
		{InterfaceValuesAssumptionKey, InterfaceValuesAssumption, d.InterfaceValues},
		{SealedInterfacesAssumptionKey, SealedInterfacesAssumption, d.SealedInterfaces},
		{TrustedInterfacesAssumptionKey, TrustedInterfacesAssumption, d.TrustedInterfaces},
		{ErrorValuesAssumptionKey, ErrorValuesAssumption, d.ErrorValues && !d.ErrorTexts},
		{ComparableErrorsKey, ComparableErrorsAssumption, d.ComparableErrors},
		{ErrorValuesAssumptionKey, ErrorTextsAssumption, d.ErrorTexts},
		{NilListsAssumptionKey, NilListsAssumption, d.NilLists},
		{FreeLocksAssumptionKey, FreeLocksAssumption, d.FreeLocks},
	}
}

func (d BoundaryDomain) Assumptions() iter.Seq2[string, string] {
	return func(yield func(string, string) bool) {
		for _, rule := range d.rules() {
			if rule.applies && !yield(rule.key, rule.text) {
				return
			}
		}
	}
}

// CheckBoundaryAssumptions checks the union for multi-root receipts.
// Missing, changed and surplus rules are all errors. Qualified assumptions
// about calls and effects are checked separately.
func CheckBoundaryAssumptions(roots []RenderInterface, recorded map[string]string) error {
	expected, skipped := map[string]string{}, map[string]string{}
	for _, r := range roots {
		maps.Insert(expected, r.BoundaryDomain().Assumptions())
		maps.Insert(skipped, r.skippedAssumptions())
	}
	for key, text := range recorded {
		if strings.HasPrefix(key, skippedFieldsKey) && skipped[key] != text {
			return fmt.Errorf("inconsistent %s assumption", key)
		}
	}
	calls, inputs := unknownCallsOf(roots)
	if recorded[UnknownCallsKey] != unknownCallsAssumption(calls, inputs) {
		return fmt.Errorf("inconsistent %s assumption", UnknownCallsKey)
	}
	parse := ""
	if slices.Contains(calls, parseFloatName) {
		parse = ParseFloatAssumption
	}
	if recorded[ParseFloatKey] != parse {
		return fmt.Errorf("inconsistent %s assumption", ParseFloatKey)
	}
	random := ""
	if slices.ContainsFunc(calls, isRandom) {
		random = RandomNumbersAssumption
	}
	if recorded[RandomNumbersKey] != random {
		return fmt.Errorf("inconsistent %s assumption", RandomNumbersKey)
	}
	for key := range skipped {
		if _, present := recorded[key]; !present {
			return fmt.Errorf("missing %s assumption", key)
		}
	}
	for _, rule := range (BoundaryDomain{}).rules() {
		want, required := expected[rule.key]
		if got, present := recorded[rule.key]; present != required || got != want {
			return fmt.Errorf("inconsistent %s assumption", rule.key)
		}
	}
	return nil
}

// String allocation can fail for lack of resources, outside modeled Go panics.
func (p *Program) stringAllocation() bool {
	return visitExpressions(p, func(e *Expr) bool {
		return e.Op == "concat" || e.Op == decimalText || e.Op == paddedText || e.Op == "byte-copy"
	})
}

// BuildsText reports whether p or a function that it calls joins text on a
// 64-bit target.
func (p *Program) BuildsText() bool {
	return p.Bits == 64 && (p.stringAllocation() || slices.ContainsFunc(p.Callees, (*Program).BuildsText))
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
func (p *Program) accessAssumptions(out map[string]string, path string, lent bool) {
	sig := p.signature()
	for i := range p.Inputs {
		if lent && i == 0 {
			continue
		}
		r := sig.input(i).role
		var rule string
		switch r.access() {
		case stableBorrow:
			rule = "stable read"
			if r == readSlice {
				out["slice_read"] = "Stable slice reads require unchanged visible contents during that call. Nil and empty slices have the same observations."
			} else if r == readMap {
				out["map_read"] = "Stable map reads require unchanged entries during that call. A map is modeled as a list of entries in which the first one with a key counts. Nil and empty maps have the same observations."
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
	if p.Erased&erasedHandover != 0 {
		out[HandoversAssumptionKey] = HandoversAssumption
	}
	if p.Erased&erasedItoa != 0 {
		out["erased."+path+".strconv.Itoa"] = path + " assumes strconv.Itoa is total."
	}
	if p.Erased&erasedNew != 0 {
		out["erased."+path+".errors.New"] = path + " assumes errors.New returns a non-nil error."
	}
	if p.Erased&erasedConcat != 0 {
		out["erased."+path+".concat"] = path + " assumes discarded message concatenation is total."
	}
	if p.Erased&erasedErrorf != 0 {
		out["erased."+path+".fmt.Errorf"] = path + errorfTrust
	}
	if p.Erased&erasedSprintf != 0 {
		out["erased."+path+".fmt.Sprintf"] = path + sprintfTrust
	}
	if p.Erased&erasedFormat != 0 {
		out["erased."+path+".fmt.Sprintf.text"] = formatAssumption(path)
	}
	if p.Erased&erasedPadding != 0 {
		out["erased."+path+".fmt.Sprintf.padding"] = path + " uses the width of a number in fmt.Sprintf. Vergo assumes that " + PaddedText
	}
	if p.Erased&erasedErrorText != 0 {
		out["erased."+path+".fmt.Errorf.text"] = path + " uses the text of an error that fmt writes. Vergo assumes that " + ErrorText
	}
	if p.Erased&erasedDigest != 0 {
		out["erased."+path+".sha256"] = path + " makes a checksum. Vergo assumes that " + DigestText
	}
	if p.Erased&erasedVariable != 0 {
		out["erased."+path+".variable"] = path + " reads a package variable that holds an error. Its package sets it only once, when the program starts, and no package that the checked code needs changes it. Vergo assumes that no other package does and that initialization has finished."
	}
	if p.Erased&erasedSearch != 0 {
		out["erased."+path+".search"] = searchAssumption(path)
	}
	if p.Erased&erasedTextSearch != 0 {
		out["erased."+path+".strings.Index"] = p.textSearchAssumption(path)
	}
	if p.trustsSort() {
		out["erased."+path+".sort"] = path + sortTrust
	}
	if p.Erased&erasedMapClone != 0 {
		out["erased."+path+".maps.Clone"] = path + cloneTrust
	}
	if p.Erased&erasedReadAll != 0 {
		out["erased."+path+".io.ReadAll"] = path + readAllTrust
	}
	if p.Erased&erasedCompare != 0 {
		out["erased."+path+".strings.Compare"] = path + compareTrust
	}
	if p.Erased&erasedSets != 0 {
		out["erased."+path+".IndexAny"] = path + setTrust
	}
	if p.Erased&erasedLog != 0 {
		out["erased."+path+".log"] = path + logTrust
	}
	if p.Erased&erasedReadLimited != 0 {
		out["erased."+path+".io.LimitedReader"] = path + readLimitedTrust
	}
	if p.Erased&erasedReadStruct != 0 {
		out["erased."+path+".binary.Read"] = path + readStructTrust
	}
	if p.Erased&erasedContexts != 0 {
		out["erased."+path+".context"] = contextsText
	}
	if p.Erased&erasedSlices != 0 {
		out["erased."+path+".slices"] = path + sliceTrust
	}
	if p.Erased&erasedPrinting != 0 {
		out["erased."+path+".printing"] = path + printingTrust
	}
	if p.Erased&erasedNumError != 0 {
		out["erased."+path+".strconv.NumError"] = path + numErrorTrust
	}
	if p.Erased&erasedTable != 0 {
		names := "a package table"
		if len(p.Variables) != 0 {
			names = strings.Join(p.Variables, ", ")
		}
		out["erased."+path+".table"] = path + " reads package variables as constants: " + names + ". The Go code of their package sets them only once, when the program starts, and no package that the checked code needs changes them. Vergo assumes that nothing else does, such as another package or a linker flag, and that initialization has finished."
	}
}

// ModelAssumptions identifies abstractions outside the Lean agreement theorem.
// Traverse the selected call graphs because a helper can hide an error result
// or compare a zone sentinel even when its caller returns only a Boolean.
func ModelAssumptions(roots []*Program) map[string]string {
	out := map[string]string{}
	root := true
	var visit func(p *Program, path string, lent bool)
	// A lent receiver is a local struct of a caller, which has checked that it
	// is non-nil and that nothing else can reach it.
	visit = func(p *Program, path string, lent bool) {
		p.accessAssumptions(out, path, lent)
		p.erasedAssumptions(out, path)
		if p.HasStorage() {
			out["storage"] = "Borrowed inputs include capacity tails and remain stable. Origin zero means fresh storage. Growth surplus is implementation dependent. Allocation assumes sufficient resources. Absence denotes a failed check or exhausted loop fuel."
			return
		}
		if !lent {
			d := p.BoundaryDomain()
			// A caller of p has checked how it uses a new struct.
			d.NewStructs, d.NilResults = d.NewStructs && root, d.NilResults && root
			d.ReturnsReceiver = d.ReturnsReceiver && root
			// What the root assumes about its receiver covers the methods it calls.
			d.WritableReceiver, d.ReadOnlyReceiver, d.BorrowedStruct = d.WritableReceiver && root, d.ReadOnlyReceiver && root, d.BorrowedStruct && root
			d.PointerValues, d.LinkedValues = d.PointerValues && root, d.LinkedValues && root
			maps.Insert(out, d.Assumptions())
		}
		if len(p.MapVisits) != 0 {
			out[MapRangeAssumptionKey] = MapRangeAssumption
		}
		if p.HasMaps() {
			if values := p.signature().values(); len(values) == 1 && !scalarType(values[0]) {
				out["map_result"] = "Origin 0 is nil, 1 and 2 name canonical input slots, and 3 is fresh. Absent payloads are ignored. Allocation succeeds."
			}
			if p.Inputs[p.MemoryWidth()] == mapRecordKey("uintptr") {
				out["map_pointer"] = "Pointer payloads are opaque identities. Zero means nil and equal tokens denote the same pointee. Pointee memory stays outside the map snapshot."
			}
		}
		if p.stringAllocation() {
			out["string_allocation"] = "Intermediate string and byte lengths fit target int. Allocation succeeds. A conversion between a string and a byte slice copies the contents."
		}
		if p.buildsSlices() || p.readsLists() && slices.ContainsFunc(p.Results, isSequence) {
			out[BuiltSlicesAssumptionKey] = BuiltSlicesAssumption
		}
		if root {
			p.sliceAssumptions(out)
		}
		if slices.ContainsFunc(p.Inputs, func(t string) bool {
			if elem, ok := listElem(t); ok {
				t = elem
			} else if _, elem, ok := mapType(t); ok {
				t = elem
			}
			return !isSlice(t) && p.holds(t, isSequence)
		}) {
			out["slice_fields"] = "A slice field is modeled as a copy of its elements. They must not change during the call. Nil and empty slices have the same observations."
		}
		if slices.ContainsFunc(append(slices.Clone(p.Inputs), p.Results...), p.holdsMap) && !p.hasHeldMaps() {
			out["map_fields"] = "A map in a struct field is modeled as a list of its entries, in which the first one with a key counts. They must not change during the call. Nil and empty maps have the same observations. The model does not say which structs share a map."
		}
		if root && p.hasHeldMaps() {
			out[HeldMapsAssumptionKey] = HeldMapsAssumption
		}
		if root && slices.ContainsFunc(p.Inputs, p.hasInnerMaps) {
			out[InnerMapsAssumptionKey] = InnerMapsAssumption
		}
		if slices.ContainsFunc(p.Inputs, holdsSlices) {
			out["map_slices"] = "A slice in a map from the caller is modeled as a copy of its elements. They must not change during the call. Nil and empty slices have the same observations."
		}
		if root && slices.ContainsFunc(p.Results, isMap) {
			out[BuiltMapsAssumptionKey] = BuiltMapsAssumption
		}
		if p.callsItself() {
			out[RecursionAssumptionKey] = RecursionAssumption
		}
		if p.WritableReceiver && !lent && summarizeEffects(p).MayPanic {
			out["receiver_panic"] = "If the method panics, the model does not describe the fields it had already written. A caller that recovers must not rely on them."
		}
		for id, r := range p.Records {
			if len(r.Skipped) != 0 && p.exchanges(id) {
				key, text := skippedAssumption(id, r.Skipped)
				out[key] = text
			}
			for _, f := range r.Fields {
				if f.Type == zoneType {
					out[zoneType] = "unique.Handle equality is token equality. The immutable net/netip sentinels z0, z4, z6noz are 0, 1, 2. Other zones have distinct tokens above 2."
				}
			}
		}
		if p.asksZones() {
			out[zoneKey] = zoneAssumption
		}
		if root && p.trustsErrors() {
			out[TrustedErrorsKey] = TrustedErrors
		}
		if root && p.Package == "math/bits" && slices.Contains(carryFunctions, p.Function) {
			out[carryKey] = carryAssumption
		}
		if root && p.roundsFloats() {
			out["float_rounding"] = floatRoundingAssumption
		}
		if root && p.validTimes {
			p.timeAssumptions(out)
		}
		if root && p.trustsWholeNumbers() {
			out["float_whole"] = wholeNumberAssumption
		}
		if p.truncatesFloats() {
			out["float_to_integer"] = floatRangeAssumption
		}
		if slices.Contains(p.Results, errorFlag) {
			out[errorFlag] = "An error result is a Bool that is true when the Go error is non-nil and false when it is nil. Its message, type and identity are not modeled. errors.New returns a non-nil error, and integer formatting and error-message concatenation are total."
		}
		root = false
		for i, child := range p.Callees {
			visit(child, fmt.Sprintf("%s/%s/%s", path, CalleeNamespace(i), assumptionName(child)), p.lent(child) || lent && child.receiverMethod())
		}
	}
	var calls []string
	inputs := false
	for _, p := range roots {
		root = true
		visit(p, assumptionName(p), false)
		calls, inputs = append(calls, p.UnknownCalls()...), inputs || p.NonNilInputs
	}
	slices.Sort(calls)
	if text := unknownCallsAssumption(slices.Compact(calls), inputs); text != "" {
		out[UnknownCallsKey] = text
	}
	if slices.ContainsFunc(calls, isRandom) {
		out[RandomNumbersKey] = RandomNumbersAssumption
	}
	if slices.Contains(calls, parseFloatName) {
		out[ParseFloatKey] = ParseFloatAssumption
	}
	if slices.ContainsFunc(roots, (*Program).hasNilPairs) {
		// NilListsAssumption says where this holds.
		for key, text := range out {
			if key != NilListsAssumptionKey {
				out[key] = sameNil.Replace(text)
			}
		}
	}
	return out
}

var sameNil = strings.NewReplacer(" Nil and empty slices have the same observations.", "", " Nil and empty maps have the same observations.", "")
