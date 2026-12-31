package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"path/filepath"

	"golang.org/x/tools/go/ssa"
)

// Location uses a package-relative filename and one-based physical Go line
// and byte column. Synthetic SSA operations can point at the enclosing loop
// or function instead of an instruction. Origin distinguishes these cases.
type Location struct {
	File   string `json:"file"`
	Line   int    `json:"line"`
	Column int    `json:"column"`
	Origin string `json:"origin"`
}

// Locations belong to the particular extraction. Keeping them off Expr and
// Node preserves semantic equality across equivalent SSA lowerings.
type sourceMap struct {
	function, loop Location
	checks         map[*Expr]Location
	renderSites    map[*Expr]token.Position
	exits          map[*Node]Location
	params         []string // Go parameter names in source order
	forwarded      bool     // the type arguments are those of the forwarded loop
}

func (l *lowering) position(pos token.Pos, origin string) Location {
	at := l.f.Prog.Fset.PositionFor(pos, false)
	return Location{File: filepath.Base(at.Filename), Line: at.Line, Column: at.Column, Origin: origin}
}

func (l *lowering) initLocations() {
	m := &l.p.locations
	m.function = l.position(l.f.Pos(), "function")
	m.loop = m.function
	m.checks = make(map[*Expr]Location)
	m.exits = make(map[*Node]Location)
	m.params = nil
	for i, x := range l.f.Params {
		if l.callback != nil && i == len(l.f.Params)-1 {
			break // Specialized away. Its captures follow as inputs.
		}
		if g := l.graph; g != nil && g.fixed[l.f] != nil && (g.fixed[l.f][i] != nil || g.functions[l.f][i] != nil || g.statics[x] != nil) {
			continue // fixedCall removed it.
		}
		m.params = append(m.params, x.Name())
	}
	if l.header == nil || l.f.Syntax() == nil {
		return
	}
	// A synthetic jump into a range loop has no token position. Prefer
	// the loop keyword if the function has one unambiguous loop site.
	var loops []token.Pos
	ast.Inspect(l.f.Syntax(), func(n ast.Node) bool {
		switch n.(type) {
		case *ast.FuncLit:
			return false
		case *ast.RangeStmt, *ast.ForStmt:
			loops = append(loops, n.Pos())
		}
		return true
	})
	if len(loops) == 1 {
		m.loop = l.position(loops[0], "loop")
	}
}

func (l *lowering) site(i ssa.Instruction) Location {
	if pos := i.Pos(); pos.IsValid() {
		return l.position(pos, "instruction")
	}
	if l.header != nil && l.header.Dominates(i.Block()) {
		return l.p.locations.loop
	}
	return l.p.locations.function
}

// Calls and signed operators can depend on a result adapter. Keep
// their SSA positions until the call graph has selected that adapter.
func (l *lowering) renderSite(e *Expr, pos token.Pos) {
	if !pos.IsValid() {
		return
	}
	m := &l.p.locations
	if m.renderSites == nil {
		m.renderSites = make(map[*Expr]token.Position)
	}
	m.renderSites[e] = l.f.Prog.Fset.PositionFor(pos, false)
}

func (p *Program) renderError(e *Expr, reason string) error {
	msg := fmt.Sprintf("%s: %s", p.Function, reason)
	if at, ok := p.locations.renderSites[e]; ok {
		return &instructionError{position: at, code: "unsupported_rendering", message: msg, feature: messageFeature(reason)}
	}
	return fmt.Errorf("%s", msg)
}

// loopSite ties each transition to the innermost source loop containing
// its header condition. A synthetic header may have no source position.
func (l *lowering) loopSite(header *ssa.BasicBlock) Location {
	if l.p.genericLoop() && l.f.Syntax() != nil {
		for _, inst := range header.Instrs {
			if _, phi := inst.(*ssa.Phi); phi || !inst.Pos().IsValid() {
				continue
			}
			var pos token.Pos
			ast.Inspect(l.f.Syntax(), func(n ast.Node) bool {
				if n == nil || inst.Pos() < n.Pos() || inst.Pos() >= n.End() {
					return false
				}
				switch n.(type) {
				case *ast.ForStmt, *ast.RangeStmt:
					pos = n.Pos()
				}
				return true
			})
			if pos.IsValid() {
				return l.position(pos, "loop")
			}
		}
	}
	return l.site(header.Instrs[0])
}

// CheckLocation locates a check in this extraction. Deserialized programs
// have no source map and return the zero location.
func (p *Program) CheckLocation(check *Expr) Location {
	return p.locations.checks[check]
}
