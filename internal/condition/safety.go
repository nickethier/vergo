package condition

import (
	"context"
	"errors"
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"path/filepath"
	"reflect"
	"slices"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

// Safety checks unsigned divisor safety in selected production functions,
// including functions without contracts. It does not model quotient values,
// prove the declared guarantees, or establish any caller's prerequisites.
func Safety(ctx context.Context, dir string, sel mc.Selection) (*SafetyPlan, error) {
	src, err := mc.Load(ctx, dir, sel)
	if err != nil {
		return nil, err
	}
	reg, err := mc.Prepare(src)
	if err != nil {
		return nil, err
	}
	g := &generator{clauses: map[string][]Requires{}, used: map[string]bool{}, work: 1 << 20, remaining: logic.MaxBytes}
	if _, err := reviewedTargets(reg, g); err != nil {
		return nil, err
	}
	plan := &SafetyPlan{Scope: src.Scope}
	if sel.Tests {
		plan.Gaps = append(plan.Gaps, mc.Gap{Reason: "test callers are outside scalar operation safety"})
	}
	for _, pkg := range src.Packages {
		if pkg.ForTest != "" || pkg.PkgPath == mc.MarkerPath {
			continue
		}
		for _, file := range pkg.Syntax {
			for _, d := range file.Decls {
				fd, ok := d.(*ast.FuncDecl)
				if !ok {
					continue
				}
				if err := ctx.Err(); err != nil {
					return nil, err
				}
				if len(plan.Sources)+len(plan.Gaps) >= logic.MaxItems {
					return nil, logic.ErrLimit
				}
				t := mc.TargetOf(pkg.TypesInfo.Defs[fd.Name].(*types.Func), nil)
				at := pkg.Fset.PositionFor(fd.Name.Pos(), false)
				handled, err := plan.viewSafety(pkg, fd, src.Width)
				if !handled && err == nil {
					start := len(plan.Sites)
					err = plan.safetyRoot(src, g, t, at)
					inputs := pkg.TypesInfo.Defs[fd.Name].(*types.Func).Signature().Params()
					for j := start; j < len(plan.Sites); j++ {
						for i := 0; i < inputs.Len(); i++ {
							label := inputs.At(i).Name()
							if label == "" || label == "_" {
								label = fmt.Sprintf("arg%d", i)
							}
							plan.Sites[j].Inputs = append(plan.Sites[j].Inputs, label)
						}
					}
				}
				if err != nil {
					if errors.Is(err, logic.ErrLimit) {
						return nil, err
					}
					plan.Gaps = append(plan.Gaps, mc.Gap{At: at, Reason: fmt.Sprintf("%s: %v", t.Name, err)})
				}
			}
		}
	}
	if len(plan.Sources) == 0 && len(plan.Gaps) == 0 {
		return nil, fmt.Errorf("no selected production functions")
	}
	return plan, nil
}

// Validate compares the complete ordered site inventory against an
// independent selection. Incomplete plans remain useful for diagnostics.
func (p *SafetyPlan) Validate(ctx context.Context, dir string, sel mc.Selection) error {
	q, err := Safety(ctx, dir, sel)
	if err != nil {
		return err
	}
	if len(q.Gaps) != 0 {
		return fmt.Errorf("incomplete safety plan: %v", q.Gaps[0])
	}
	if !reflect.DeepEqual(p, q) {
		return fmt.Errorf("safety plan differs from selected source")
	}
	return nil
}

func (p *SafetyPlan) safetyRoot(src mc.Source, g *generator, t mc.Target, at token.Position) error {
	if t.Receiver != "" || t.Name == "init" || t.Name == "_" {
		return fmt.Errorf("expected an ordinary package function")
	}
	prog, err := extractProgram(src, t)
	if err != nil {
		return err
	}
	if prog.Entry == nil || prog.Step != nil || prog.HasStorage() || prog.HasUnwind() || len(prog.Results) != 1 || safetySort(prog.Results[0]) == 0 {
		return fmt.Errorf("expected an acyclic single-result scalar program")
	}
	for _, input := range prog.Inputs {
		if safetySort(input) == 0 {
			return fmt.Errorf("unsupported scalar safety input %s", input)
		}
	}
	// Go short-circuit booleans can jump to a shared return block.
	// A join that performs more work needs separate parameter binding.
	for _, b := range prog.Blocks {
		if b.Body.Kind != "return" || len(b.Body.Checks) != 0 {
			return fmt.Errorf("unsupported nonterminal join")
		}
	}
	f, s, err := scalarFrame(g, prog)
	if err != nil {
		return err
	}
	s.Location = core.Location{File: filepath.Base(at.Filename), Line: at.Line, Column: at.Column, Origin: "function"}
	p.Sources = append(p.Sources, s)
	return p.safetyBranch(t, &f, prog.Entry, f.spec.Assumptions, "entry")
}

// The checks dominate all uses of partial results. Only an execution on
// which an earlier divisor was nonzero can reach the following operation.
// Each such fact is added after emitting its own independent obligation.
func (p *SafetyPlan) safetyBranch(t mc.Target, f *frame, n *core.Node, hyps []uint32, path string) error {
	f.work -= 1 + len(path)
	if f.work < 0 || len(f.spec.Nodes) >= logic.MaxItems {
		return logic.ErrLimit
	}
	for i, e := range n.Checks {
		site := fmt.Sprintf("%s.check%d", path, i)
		switch e.Op {
		case "call":
			// Argument checks precede this call. A total helper cannot
			// introduce another fault. If a subsequent guard needs its
			// result, expr rejects the unavailable value.
			if !f.p.Callees[e.ID].TotalScalarHelper() {
				return fmt.Errorf("%s: partial callee", site)
			}
			continue
		case "/", "%":
			if e.Type != "uint8" && e.Type != "uint64" {
				return fmt.Errorf("%s: unsupported divisor type %s", site, e.Type)
			}
		default:
			return fmt.Errorf("%s: unsupported check %s", site, e.Op)
		}
		divisor, err := f.expr(e.Args[1])
		if err != nil {
			return fmt.Errorf("%s divisor: %w", site, err)
		}
		zero := f.add(logic.Node{Op: logic.Const, Sort: safetySort(e.Type)})
		eq := f.add(logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{divisor, zero}})
		nonzero := f.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{eq}})
		spec := f.spec
		spec.Assumptions = hyps
		spec.Conclusion = nonzero
		entry, err := f.emit(spec, site)
		if err != nil {
			return err
		}
		p.Sites = append(p.Sites, SafetySite{Owner: t, Operation: e.Op, Path: site, At: f.p.CheckLocation(e), Goal: entry.Claim})
		hyps = append(hyps, nonzero)
	}
	switch n.Kind {
	case "return", "jump":
		return nil
	case "branch":
		// In e.g. x/y > 0 && y != 0, the division has already
		// happened. Neither terminal arm needs a quotient semantics.
		terminal := func(arm *core.Node) bool { return (arm.Kind == "return" || arm.Kind == "jump") && len(arm.Checks) == 0 }
		if terminal(n.Yes) && terminal(n.No) {
			return nil
		}
		guard := n.Cond
		if guard.Op == "!=" {
			eq := *guard
			eq.Op = "=="
			guard = &core.Expr{Op: "!", Type: "bool", Args: []*core.Expr{&eq}}
		}
		cond, err := f.expr(guard)
		if err != nil {
			return fmt.Errorf("%s guard: %w", path, err)
		}
		if err := p.safetyBranch(t, f, n.Yes, append(slices.Clip(hyps), cond), path+".yes"); err != nil {
			return err
		}
		neg := f.add(logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{cond}})
		return p.safetyBranch(t, f, n.No, append(hyps, neg), path+".no")
	default:
		return fmt.Errorf("%s: unsupported exit %s", path, n.Kind)
	}
}

// Keep this slice independent of additional platform-dependent sorts.
func safetySort(t string) logic.Sort {
	switch t {
	case "uint8":
		return logic.BV8
	case "uint64":
		return logic.BV64
	case "bool":
		return logic.Bool
	}
	return 0
}
