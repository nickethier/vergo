package core

import (
	"maps"
	"testing"

	"golang.org/x/tools/go/ssa"
)

func TestFrameSlot(t *testing.T) {
	a, b := new(ssa.Alloc), new(ssa.Alloc)
	initial := &Expr{Op: "arg", Type: "uint64"}
	next := &Expr{Op: "arg", Type: "uint64", ID: 1}
	store := bindings{a: initial, b: initial}
	cell := liveCell(a, "uint64")
	alias := liveCell(a, "uint64")
	snapshot := frozenValue(cell.load(store))
	fork := maps.Clone(store)
	if !cell.write(fork, next) || alias.load(fork) != next {
		t.Fatal("alias missed the write")
	}
	if snapshot.load(fork) != initial || cell.load(store) != initial || liveCell(b, "uint64").load(fork) != initial {
		t.Fatal("write changed a frozen operand, another branch or a distinct cell")
	}
	if snapshot.valueType() != cell.valueType() || snapshot.write(store, next) {
		t.Fatal("a frozen operand must preserve its type and reject writes")
	}
	wrong := liveCell(a, "bool")
	if wrong.load(store) != nil || wrong.write(store, boolLiteral(true)) || cell.write(store, boolLiteral(true)) || cell.load(store) != initial {
		t.Fatal("accepted a mistyped access")
	}
	missing := liveCell(new(ssa.Alloc), "uint64")
	if missing.write(store, next) || liveCell(nil, "uint64").load(bindings{nil: initial}) != nil {
		t.Fatal("accessed an uninitialized cell or a reserved nil binding")
	}
}
