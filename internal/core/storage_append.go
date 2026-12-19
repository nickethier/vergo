package core

import (
	"maps"

	"golang.org/x/tools/go/ssa"
)

func storageWrites(rest []ssa.Instruction) bool {
	for _, inst := range rest {
		switch x := inst.(type) {
		case *ssa.Store:
			return true
		case *ssa.Call:
			b, ok := x.Call.Value.(*ssa.Builtin)
			if !ok || b.Name() == "copy" || b.Name() == "append" {
				return true
			}
		}
	}
	return false
}

// Expand only a write-bearing continuation. The append itself is guarded
// once before dispatch. Reuse writes the extended prefix into the same
// backing object, growth binds a disjoint root and leaves all old aliases
// intact. Both paths use the normal window and copy operations.
func splitAppend(n *Node, env storageEnv, call *ssa.Call, ext *Expr, resume func(storageEnv, ...*Expr) (*Node, error)) (*Node, error) {
	dst := ext.Args[0]
	root := storageRoot(dst)
	length := &Expr{Op: "len", Type: "int", Args: []*Expr{ext}}
	capacity := &Expr{Op: "cap", Type: "int", Args: []*Expr{dst}}
	grew := &Expr{Op: ">", Type: "bool", Args: []*Expr{length, capacity}}
	return walkBranch(n, grew, env, maps.Clone[storageEnv], func(path storageEnv, edge int) (*Node, error) {
		if edge == 0 {
			// The growth policy supplies zeroed spare cells.
			fresh := &Expr{Op: "alloc", Type: owned, Args: []*Expr{length, {Op: "cap", Type: "int", Args: []*Expr{ext}}}}
			path[call] = &Expr{Op: "copyAt", Type: owned, Args: []*Expr{fresh, fresh, ext}}
			return resume(path, fresh)
		}
		zero := &Expr{Op: "const", Type: "int", Value: "0"}
		full := &Expr{Op: "window", Type: localView, Args: []*Expr{dst, zero, capacity, capacity}}
		path.update(root, &Expr{Op: "copyAt", Type: owned, Args: []*Expr{root, full, ext}})
		result := &Expr{Op: "window", Type: localView, Args: []*Expr{path[call.Call.Args[0]], zero, length, capacity}}
		path[call] = result
		return resume(path, full, result)
	})
}
