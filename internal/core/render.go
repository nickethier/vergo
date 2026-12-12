package core

import (
	_ "embed"
	"fmt"
	"slices"
	"strings"
)

//go:embed Interpreter.lean
var interpreter string

// A view determines the boundary representation required by a contract.
// It does not inspect the function name, block count or branch topology.
type view struct {
	p                                              *Program
	mode                                           string
	names, slots                                   []string
	bind, slotBind, stepType, out, timeout, budget string
	callee                                         []string
	mid, wrapped, partial                          *Expr
	binding                                        string
	quote                                          bool
	err                                            error
}

func (v *view) reject(msg string) {
	if v.err == nil {
		v.err = fmt.Errorf("%s: %s", v.p.Function, msg)
	}
}
func numbered(prefix string, n int) []string {
	a := make([]string, n)
	for i := range a {
		a[i] = fmt.Sprintf("%s%d", prefix, i)
	}
	return a
}
func binder(names []string, t string) string {
	if len(names) == 0 {
		return ""
	}
	return " (" + strings.Join(names, " ") + " : " + t + ")"
}
func signature(p *Program, in, out string) bool {
	return strings.Join(p.Inputs, ",") == in && strings.Join(p.Results, ",") == out
}
func every(ts []string, t string) bool {
	for _, s := range ts {
		if s != t {
			return false
		}
	}
	return true
}

func newView(p *Program, k string) (*view, error) {
	v := &view{p: p, mode: k, slots: numbered("s", len(p.Slots)), budget: "(xs.length+1)", timeout: ".exhausted", out: "Step"}
	ok := false
	switch k {
	case "move", "sequence":
		// Both contracts use the same value representation. The signature
		// constrains which claims the caller may attach to the emitted tuple.
		inputs := []string{PoolType, "uint64"}
		results := []string{PoolType, "bool"}
		helpers := 0
		if k == "sequence" {
			inputs = append(inputs, "uint64")
			results = append(results, "bool")
			helpers = 1
		}
		ok = p.Step == nil && len(p.Callees) == helpers && slices.Equal(p.Inputs, inputs) && slices.Equal(p.Results, results)
		if ok {
			v.mode = "values"
			v.names = []string{"p", "n", "m"}[:len(p.Inputs)]
			types := map[string]string{PoolType: "Pool", "uint64": "Nat", "bool": "Bool"}
			for i, t := range p.Inputs {
				v.bind += binder(v.names[i:i+1], types[t])
			}
			out := make([]string, len(p.Results))
			for i, t := range p.Results {
				out[i] = types[t]
			}
			v.out = strings.Join(out, " × ")
		}
	case "scalar":
		ok = p.Step == nil && len(p.Results) == 1 && len(p.Callees) == 0
		for _, t := range append(slices.Clone(p.Inputs), p.Results...) {
			ok = ok && (t == "bool" || t == "uint64")
		}
		v.names = numbered("x", len(p.Inputs))
		v.bind = binder(v.names, "Nat")
		v.out = "Outcome"
	case "byte-loop":
		ok = p.Step != nil && every(p.Inputs, "uint8") && every(p.Slots, "uint8") && slices.Equal(p.Results, []string{"uint8"}) && len(p.Callees) == 0
		v.names = numbered("x", len(p.Inputs))
		v.bind = binder(v.names, "Nat")
		v.slotBind = binder(v.slots, "Nat")
		v.out = "Option Nat"
		v.budget = "256"
		v.timeout = "none"
	case "less", "compare", "unary":
		ok = p.Step == nil && every(p.Inputs, "uint64") && len(p.Inputs) == 2 && len(p.Results) == 1
		v.names = []string{"x", "y"}
		v.out = "Bool"
		if k == "unary" {
			ok = signature(p, "uint64", "bool") && p.Step == nil && len(p.Callees) == 0
			v.names = []string{"x"}
		} else if k == "compare" {
			ok = ok && p.Results[0] == "int"
			v.out = "Int"
		} else {
			ok = ok && p.Results[0] == "bool"
		}
		v.bind = binder(v.names, "Nat")
	case "add64":
		ok = signature(p, "uint64,uint64,uint64", "uint64,uint64") && p.Step == nil && len(p.Callees) == 0
		v.names = []string{"x", "y", "c"}
		v.bind = binder(v.names, "BitVec 64")
		v.out = "BitVec 64 × BitVec 64"
	case "equal", "index", "min", "max", "contains":
		switch k {
		case "equal":
			ok = signature(p, "[]uint64,[]uint64", "bool")
		case "index":
			ok = signature(p, "[]uint64,uint64", "int")
		case "contains":
			ok = signature(p, "[]uint64,uint64", "bool")
		default:
			ok = signature(p, "[]uint64", "uint64")
		}
		if k == "contains" {
			ok = ok && p.Step == nil && len(p.Callees) == 1
		} else {
			ok = ok && p.Step != nil && len(p.Callees) == 0 && (slices.Equal(p.Slots, []string{"int"}) || slices.Equal(p.Slots, []string{"int", "uint64"}))
		}
		v.mode = "scan"
		v.names = []string{"xs", "ys", "key"}
		v.bind = " (xs ys : List Nat) (key : Nat)"
		v.slots = []string{"i", "acc"}
		v.slotBind = binder(v.slots, "Nat")
	case "sorted", "lex":
		ok = p.Step != nil && slices.Equal(p.Slots, []string{"int"}) && len(p.Callees) == 1 &&
			((k == "sorted" && signature(p, "[]uint64", "bool")) || (k == "lex" && signature(p, "[]uint64,[]uint64", "int")))
		v.mode = "signed"
		v.names = []string{"xs", "ys"}
		v.bind = binder(v.names, "List Nat")
		v.slots = []string{"i"}
		v.slotBind = binder(v.slots, "Int")
	case "lower-bound", "binary":
		ok = p.Step != nil && slices.Equal(p.Slots, []string{"int", "int"}) && len(p.Callees) <= 2
		v.names = []string{"xs", "key"}
		v.bind = " (xs : List Nat) (key : Nat)"
		v.slots = []string{"lo", "hi"}
		v.slotBind = binder(v.slots, "Nat")
		v.timeout = "none"
		v.out = "Option Nat"
		if k == "binary" {
			ok = ok && signature(p, "[]uint64,uint64", "int,bool")
			v.out = "Option (Nat × Bool)"
		} else {
			ok = ok && signature(p, "[]uint64,uint64", "int") && len(p.Callees) <= 1
		}
	case "mid":
		ok = signature(p, "int,int", "int") && p.Step == nil && len(p.Callees) == 0
		v.names = []string{"lo", "hi"}
		v.bind = binder(v.names, "Nat")
		v.out = "Option Nat"
	}
	if !ok {
		return nil, fmt.Errorf("signature or loop state incompatible with %s", k)
	}
	v.stepType = v.out
	if p.Step != nil {
		v.stepType = "Step"
	}
	return v, nil
}

// Render checks the same typed graph used by Eval and emits a proof-facing
// definition plus a quoted computation for the shared Lean interpreter.
func Render(p *Program, kind string) (string, error) {
	if err := Validate(p); err != nil {
		return "", err
	}
	body, err := unit(p, kind)
	if err != nil {
		return "", err
	}
	// A caller and its callee must use the same structure declaration.
	if slices.Contains(p.Inputs, PoolType) {
		body = "structure Pool where\n  a : Nat\n  b : Nat\n  deriving DecidableEq, Repr\n\n" + body
	}
	return interpreter + "\n" + body, nil
}
func unit(p *Program, kind string) (string, error) {
	v, err := newView(p, kind)
	if err != nil {
		return "", err
	}
	var b strings.Builder
	used := map[string]bool{}
	for _, q := range p.Callees {
		var ns, k string
		switch {
		case kind == "sequence":
			ns, k = "Transfer", "move"
		case kind == "contains":
			ns, k = "Child", "index"
		case kind == "lower-bound":
			ns, k = "Mid", "mid"
		case (kind == "binary" || kind == "sorted" || kind == "lex") && len(q.Inputs) == 2:
			ns, k = "Cmp", "less"
			if kind == "lex" {
				k = "compare"
			}
		case (kind == "binary" || kind == "compare" || kind == "less") && len(q.Inputs) == 1:
			ns, k = "Predicate", "unary"
		default:
			return "", fmt.Errorf("unsupported callee signature in %s", kind)
		}
		if used[ns] {
			return "", fmt.Errorf("multiple callees of type %s", ns)
		}
		used[ns] = true
		body, e := unit(q, k)
		if e != nil {
			return "", e
		}
		fmt.Fprintf(&b, "namespace %s\n%s\nend %s\n", ns, body, ns)
		v.callee = append(v.callee, ns)
	}
	if (kind == "binary" || kind == "sorted" || kind == "lex") && !used["Cmp"] {
		return "", fmt.Errorf("missing ordered comparator")
	}
	if used["Predicate"] {
		name := "unary"
		if kind == "binary" {
			name = "isNaN"
		}
		fmt.Fprintf(&b, "def %s (x : Nat) : Bool := Predicate.implementation x\n", name)
	}
	if v.mode == "signed" {
		fmt.Fprintf(&b, "def indexLimit : Int := %d\n", uint64(1)<<(p.Bits-1))
	} else {
		fmt.Fprintf(&b, "def indexLimit : Nat := %d\n", uint64(1)<<(p.Bits-1))
	}
	body := v.render()
	v.effects(p.Entry, map[*Expr]bool{})
	v.effects(p.Step, map[*Expr]bool{})
	if v.err != nil {
		return "", v.err
	}
	return b.String() + body, nil
}
