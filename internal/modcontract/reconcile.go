package modcontract

import (
	"fmt"
	"path/filepath"
	"reflect"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
)

// Occurrence keeps local expression numbers scoped to one expansion.
// Multiple paths can evaluate copies of the same source call.
type Occurrence struct {
	Source Site
	Root   Target
	Path   string
	Local  int
}

// Reconcile compares an inventory to independently selected typed source,
// then accounts for every direct site in the selected scalar roots. The
// caller supplies current core extractions. This checks coverage only,
// never establishes equivalence of a supplied IR with a Go implementation.
func Reconcile(src Source, targets []Target, inventory Inventory, programs []*core.Program) ([]Occurrence, error) {
	current, err := DiscoverCalls(src, targets)
	if err != nil {
		return nil, err
	}
	if !reflect.DeepEqual(current, inventory) {
		return nil, fmt.Errorf("inventory differs from selected source")
	}
	if len(current.Gaps) > 0 {
		return nil, fmt.Errorf("incomplete inventory: %v", current.Gaps[0])
	}
	type key struct {
		caller, callee Target
		file           string
		line, col      int
	}
	index := map[key]Site{}
	wanted := map[Target]bool{}
	for _, t := range targets {
		if t.Receiver != "" || t.Instance != "" {
			return nil, fmt.Errorf("unsupported scalar target %v", t)
		}
		wanted[t] = true
	}
	required := map[Target]bool{}
	for _, s := range current.Sites {
		k := key{s.Caller, s.Callee, filepath.Base(s.At.Filename), s.At.Line, s.At.Column}
		if _, exists := index[k]; exists {
			return nil, fmt.Errorf("ambiguous call at %s", s.At)
		}
		index[k] = s
		required[s.Caller] = true
	}
	var out []Occurrence
	seen := map[Site]bool{}
	budget := logic.MaxItems
	for _, p := range programs {
		if p == nil {
			return nil, fmt.Errorf("nil program")
		}
		if err := core.Validate(p); err != nil {
			return nil, err
		}
		root := Target{Package: p.Package, Name: p.Function}
		if !required[root] {
			return nil, fmt.Errorf("unexpected or duplicate caller %v", root)
		}
		delete(required, root)
		var walk func(*core.Program, *core.Node, string) error
		walk = func(fn *core.Program, n *core.Node, path string) error {
			if n == nil {
				return nil
			}
			budget -= 1 + len(path)
			if budget < 0 {
				return logic.ErrLimit
			}
			if fn.Step != nil || len(fn.Blocks) > 0 || fn.Recursive || fn.Bits != int(src.Width) || len(fn.TypeArgs) > 0 {
				return fmt.Errorf("unsupported scalar caller %s", fn.Function)
			}
			caller := Target{Package: fn.Package, Name: fn.Function}
			for _, e := range n.Checks {
				if e.Op != "call" {
					continue
				}
				callee := fn.Callees[e.ID]
				target := Target{Package: callee.Package, Name: callee.Function}
				at := fn.CheckLocation(e)
				next := fmt.Sprintf("%s.call%d[%s:%d:%d]", path, e.Site, at.File, at.Line, at.Column)
				if wanted[target] {
					s, ok := index[key{caller, target, at.File, at.Line, at.Column}]
					if !ok || at.Origin != "instruction" {
						return fmt.Errorf("unmatched lowered call %s in %v", next, caller)
					}
					out = append(out, Occurrence{s, root, next, e.Site})
					if caller == root {
						seen[s] = true
					}
				}
				if err := walk(callee, callee.Entry, next+".entry"); err != nil {
					return err
				}
			}
			if err := walk(fn, n.Yes, path+".yes"); err != nil {
				return err
			}
			return walk(fn, n.No, path+".no")
		}
		if err := walk(p, p.Entry, "entry"); err != nil {
			return nil, err
		}
	}
	if len(required) > 0 || len(seen) != len(index) {
		return nil, fmt.Errorf("missing caller or call site: matched %d of %d", len(seen), len(index))
	}
	return out, nil
}
