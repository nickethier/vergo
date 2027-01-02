// Package core is Vergo's typed, structured SSA representation.
package core

// Records are keyed by Go type identity. Fields retain declaration order.
type Record struct {
	Name     string
	Fields   []Field
	Skipped  []SkippedField `json:",omitempty"` // Go fields without a model, absent from Fields
	Pointer  bool           `json:",omitempty"` // a pointer, as a nil flag and the contents
	Linked   bool           `json:",omitempty"` // a pointer in a list or tree. Fields is empty, see linked.go
	Variant  bool           `json:",omitempty"` // an interface, as a Kind and a field for each of Types
	Types    []VariantType  `json:",omitempty"`
	Sealed   bool           `json:",omitempty"` // Types has every type that the interface can hold
	Trusted  bool           `json:",omitempty"` // Sealed is an assumption about other packages
	Answers  []ErrorAnswer  `json:",omitempty"` // for errors, what they wrap
	Leaves   int            `json:",omitempty"` // Kinds up to this one wrap nothing
	Identity int            `json:",omitempty"` // identity of an outside error, or 0 if unused
	Message  int            `json:",omitempty"` // for errors, the field with the text of one with no listed Kind, or 0
}
type Field struct{ Name, Type string }

// Types include bool, float32 and float64 (as the bits of the number), uint8, uint16, uint32, uint64, int, int32 (including rune), int64, uint, []uint64, record keys,
// opaque netip zone tokens and error nilness results.
// A multi-result call is a transient tuple consumed by extract.
type Program struct {
	locations         sourceMap     // nonsemantic, excluded from serialized IR
	joined            bool          // projectLoopCall made it from two valid programs
	holed             bool          // Code was taken out to look for more blockers. No proof can use the model.
	short             string        // see shortenTimes
	timeAnswers       bool          // a rule or a function that it calls gets only valid times from unknown code
	validTimes        bool          // a rule covers valid times only
	places            map[*Expr]int // where the calls are until threadWorld runs, see clock.go
	clock             []clockCall   // the calls that read the clock, in the order of a run
	Version           int
	Erased            erasedOperations  `json:"erased_operations,omitempty"`
	Variables         []string          `json:"variables,omitempty"` // package variables read as constants, sorted
	Records           map[string]Record `json:",omitempty"`
	Package, Function string
	InlinedStorage    string   `json:"inlined_storage,omitempty"`
	StorageTypeArity  *int     `json:"storage_type_arity,omitempty"` // nil on historical storage helpers
	InlinedLoop       string   `json:"inlined_loop,omitempty"`       // origin of a forwarded loop and its type arguments
	TypeArgs          []string `json:"type_args,omitempty"`          // ordered Go identities before representation lowering
	Bits              int
	Variadic          bool     `json:"variadic,omitempty"`       // a Go call passes the last input with ...
	Unknown           []string `json:"unknown_calls,omitempty"`  // calls to code from outside in this function, sorted
	World             int      `json:"world,omitempty"`          // where the answers of such calls come from, see threadWorld
	NonNilInputs      bool     `json:"non_nil_inputs,omitempty"` // The model leaves out inputs with a nil dependency.
	MapVisits         []int    `json:"map_visits,omitempty"`     // map inputs with a range loop, which a run enters at most once
	MapOrder          bool     `json:",omitempty"`               // trailing inputs are synthetic map order witnesses
	// Without a traversal count, one final Boolean selects the first key of
	// a map[bool]. Otherwise each dynamic traversal of a map with MapKeys
	// constant keys has its own witness, in execution order.
	MapTraversals    int  `json:"map_traversals,omitempty"`
	MapKeys          int  `json:"map_keys,omitempty"`
	FailureState     bool `json:",omitempty"` // panic exits carry all observable snapshots
	Writable         bool `json:",omitempty"` // synthetic slice state result
	WritableReceiver bool `json:"writable_receiver,omitempty"`
	// ReadOnlyReceiver marks input zero as a snapshot of a non-nil,
	// stable pointer receiver. Keep this distinction in serialized IR.
	ReadOnlyReceiver bool            `json:"read_only_receiver,omitempty"`
	ReceiverStores   []ReceiverStore `json:"receiver_stores,omitempty"`
	// OwnFuel says that every call to a function with a loop starts with as much
	// fuel as this function got.
	OwnFuel   bool `json:"own_fuel,omitempty"`
	Recursive bool `json:",omitempty"` // direct calls to self use selfCallee
	// SmallSteps says that code after branches is in callees, see long_branches.go.
	SmallSteps             bool `json:"small_steps,omitempty"`
	Inputs, Results, Slots []string
	// StructSlots gives the slot in which a loop keeps each local struct, or -1.
	// A slot belongs to one struct for the whole loop.
	StructSlots []int `json:"struct_slots,omitempty"`
	// NewResults lists the results that are pointers to new structs in Go. The
	// model has their contents.
	NewResults []int `json:"new_results,omitempty"`
	// NilResults lists those that can be nil. The last result is then a non-nil
	// error, and the model has a zero struct.
	NilResults []int `json:"nil_results,omitempty"`
	// ReturnsReceiver says that the Go result is the receiver pointer itself. The
	// model leaves it out, because the final receiver already describes it.
	ReturnsReceiver bool       `json:"returns_receiver,omitempty"`
	Blocks          []Block    `json:",omitempty"`
	Entry, Step     *Node      // Step absent for acyclic code
	Callees         []*Program `json:",omitempty"` // nonrecursive; stable IDs by first use
}

const selfCallee = -1

// callee resolves an already checked call reference.
func (p *Program) callee(id int) *Program {
	if id == selfCallee {
		return p
	}
	return p.Callees[id]
}

type Node struct {
	Target int `json:",omitempty"` // jump to Blocks[Target-1]
	// Version 2 records ordered direct receiver writes before this terminator.
	// Version 1 keeps the straight-line log on Program for frozen models.
	ReceiverStores []ReceiverStore `json:"receiver_stores,omitempty"`
	Kind           string          // branch, return, jump, next (simultaneous), panic, nilFault, propagate
	OnFailure      [][]*Expr       `json:",omitempty"` // pre-check state, in Checks order, for FailureState programs
	Checks         []*Expr         `json:",omitempty"` // partial operations evaluated in this block, in source order
	Cond           *Expr           `json:",omitempty"`
	Yes, No        *Node           `json:",omitempty"`
	Values         []*Expr         `json:",omitempty"`
}
type Expr struct {
	// Site distinguishes calls and mutable stores with identical operands.
	// Numbered from zero in each function, independently of callee ID.
	Site     int     `json:"site,omitempty"`
	Op, Type string  // arg, slot, const, len, read, store, call, convert, min/max, !, complement, float-bits, float-negate, float-floor, float-ceil, float-trunc, float-round, float-add, float-sub, float-mul, float-div, or Go binary token
	ID       int     `json:",omitempty"` // arg/slot/callee/field/result index, or selfCallee
	Value    string  `json:",omitempty"` // decimal (the bits of a floating-point number) or true/false
	Args     []*Expr `json:",omitempty"` // len(slice), read(slice,index), lookup(key,key1,value1,...,other), etc
}
