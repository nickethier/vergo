package core

import (
	_ "embed"
	"fmt"
	"slices"
	"strconv"
	"strings"
)

//go:embed Storage.lean
var storageLean string

func storageTerm(names []string, e *Expr) string {
	switch e.Op {
	case "arg":
		return fmt.Sprintf("(Storage.borrow %s %d)", names[e.ID], e.ID+1)
	case "slot":
		return fmt.Sprintf("(slots[%d]!)", e.ID)
	case "const":
		if e.Type == "bool" {
			return e.Value
		}
		return "(" + e.Value + " : Nat)"
	}
	op := map[string]string{"+": "(Storage.add storageLimit)", "<": "Storage.lt", ">": "Storage.gt", "==": "Storage.eq", "!=": "Storage.ne", "extend": "(Storage.extend grow)"}[e.Op]
	if (e.Op == "<" || e.Op == ">") && e.Args[0].Type == "int" {
		if e.Op == "<" {
			op = "(Storage.signedLt storageLimit)"
		} else {
			op = "(Storage.signedGt storageLimit)"
		}
	}
	if op == "" {
		op = "Storage." + e.Op
	}
	args := make([]string, len(e.Args))
	for i, a := range e.Args {
		args[i] = storageTerm(names, a)
	}
	return par(app(op, args))
}

func storageCheck(names []string, x *Expr) string {
	a := make([]string, len(x.Args))
	for i, y := range x.Args {
		a[i] = storageTerm(names, y)
	}
	switch x.Op {
	case "read", "store":
		return a[1] + " < Storage.len " + a[0]
	case "head":
		return "0 < Storage.len " + a[0]
	case "window":
		return fmt.Sprintf("%s ≤ %s ∧ %s ≤ %s ∧ %s ≤ Storage.cap %s", a[1], a[2], a[2], a[3], a[3], a[0])
	case "alloc":
		return a[0] + " ≤ " + a[1] + " ∧ " + a[1] + " < storageLimit"
	case "extend":
		return "Storage.len " + a[0] + " + Storage.len " + a[1] + " < storageLimit"
	}
	panic("unvalidated storage check")
}

func (abi *RenderInterface) storageNode(names []string, n *Node) string {
	var s string
	switch n.Kind {
	case "branch":
		s = branch(storageTerm(names, n.Cond)+" = true", abi.storageNode(names, n.Yes), abi.storageNode(names, n.No))
	case "return":
		s = "(some (.inl " + storageTerm(names, n.Values[0]) + "))"
	case "next":
		var args []string
		for _, v := range n.Values {
			args = append(args, storageTerm(names, v))
		}
		s = "(some (.inr [" + strings.Join(args, ", ") + "]))"
	}
	for _, e := range slices.Backward(n.Checks) {
		// Preserve arithmetic sites in the IR, but addition itself is total.
		if storageCheckKind(e) == checkInt {
			continue
		}
		guard := storageCheck(names, e)
		abi.Guards = append(abi.Guards, guard)
		s = branch(guard, s, "(none)")
	}
	return s
}

// Names that a storage model can mention besides its inputs.
var storageNames = map[string]bool{"storageLimit": true, "implementationStep": true, "interpretedStep": true, "Window": true, "List": true, "Nat": true, "Option": true}

func renderStorage(p *Program, kind string) (string, RenderInterface, error) {
	if kind != "auto" {
		return "", RenderInterface{}, fmt.Errorf("storage requires automatic rendering")
	}
	names := chooseNames(p.goInputs(), numbered("x", len(p.Inputs)), storageNames)
	bind := " (grow : Storage.Grow)" + binder(names, "Window")
	args := " grow " + strings.Join(names, " ")
	fuel := "1"
	for _, x := range names {
		fuel += " + " + x + ".data.length"
	}
	v := RenderValue{GoType: borrowed, LeanType: "Window", Min: "0", Max: strconv.FormatUint((1<<(p.Bits-1))-1, 10), Element: &RenderValue{GoType: "uint64", LeanType: "Nat", Width: 64, Min: "0", Max: "18446744073709551615"}}
	abi := RenderInterface{InlinedStorage: p.InlinedStorage, TypeArgs: slices.Clone(p.TypeArgs), Bits: p.Bits, Function: p.Function, Declaration: "def implementation" + bind + " : Option Window", LeanResult: "Option Window", Adapter: "storage", MayReject: true, MayExhaust: p.Step != nil, Results: []RenderValue{v}, Binders: []RenderBinder{{Name: "grow", Value: RenderValue{LeanType: "Storage.Grow"}, Padding: true}}}
	for _, x := range names {
		abi.Binders = append(abi.Binders, RenderBinder{Name: x, Value: v})
	}
	for range p.Slots {
		abi.Slots = append(abi.Slots, v)
	}
	src := interpreter + storageLean + fmt.Sprintf("\ndef storageLimit : Nat := %d\nset_option maxRecDepth 4096\nset_option maxHeartbeats 1000000\n", uint64(1)<<(p.Bits-1))
	for i, name := range []string{"implementation", "interpreted"} {
		if i == 1 {
			src += "\n-- Agreement certificate\n"
		}
		node := abi.storageNode
		if i == 1 {
			node = interpretStorage
		}
		step := "none"
		if p.Step != nil {
			step = node(names, p.Step)
		}
		src += define(name+"Step", bind+" (slots : List Window)", "Storage.Edge", step)
		src += define(name, bind, "Option Window", "Storage.run ("+name+"Step"+args+") ("+fuel+") ("+node(names, p.Entry)+")")
	}
	return src + "\ndef Agreement : Prop := " + forall(bind, "implementation"+args+" = interpreted"+args) + "\ntheorem validated : Agreement := by unfold Agreement; intros; rfl\n", abi, nil
}
