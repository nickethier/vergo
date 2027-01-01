package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"maps"
	"slices"
)

func (p *proof) fork(fact string) *proof {
	q := *p
	q.m = maps.Clone(p.m)
	q.vars = slices.Clone(p.vars)
	q.facts = append(slices.Clone(p.facts), fact)
	return &q
}
func (p *proof) checkClause(c clause, phase string) {
	v := p.expr(c.e, p.m, true)
	p.prove(c.e, v, phase+" "+c.text)
	p.facts = append(p.facts, v)
}

// Paths carry explicit exit kinds until consumed by the enclosing scope.
func run(paths []*proof, stmts []ast.Stmt) []*proof {
	for _, s := range stmts {
		var next []*proof
		live := false
		for _, p := range paths {
			if p.edge != "" {
				next = append(next, p)
				continue
			}
			live = true
			next = append(next, p.step(s)...)
		}
		if !live {
			fail(s, "unreachable statement")
		}
		if len(next) > 512 {
			fail(s, "path budget exceeded")
		}
		paths = next
	}
	return paths
}
func clean(m, outer env) {
	for n := range m {
		if _, ok := outer[n]; !ok {
			delete(m, n)
		}
	}
}
func (p *proof) scoped(b *ast.BlockStmt) []*proof {
	outer := maps.Clone(p.m)
	pre, post, body := header(b.List, false)
	for _, c := range pre {
		p.checkClause(c, "block entry")
	}
	paths := run([]*proof{p}, body)
	for _, q := range paths {
		for _, c := range post {
			q.checkClause(c, "block exit "+q.edge)
		}
		clean(q.m, outer)
	}
	return paths
}
func (p *proof) step(s ast.Stmt) []*proof {
	if c, ok := marker(s); ok {
		if c.kind != "assert" {
			fail(s, "misplaced "+c.kind)
		}
		p.checkClause(c, "point")
		return []*proof{p}
	}
	switch x := s.(type) {
	case *ast.ExprStmt:
		if call, ok := x.X.(*ast.CallExpr); ok {
			if id, ok := call.Fun.(*ast.Ident); ok && info.Uses[id] == types.Universe.Lookup("panic") {
				p.prove(s, "false", "panic unreachable")
				p.edge = "panic"
				return []*proof{p}
			}
		}
		fail(s, "unsupported expression statement")
	case *ast.AssignStmt:
		if len(x.Lhs) != 1 || len(x.Rhs) != 1 || (x.Tok != token.ASSIGN && x.Tok != token.DEFINE) {
			fail(s, "expected single binding")
		}
		id, ok := x.Lhs[0].(*ast.Ident)
		if ok && id.Name == "_" && x.Tok == token.ASSIGN {
			p.expr(x.Rhs[0], p.m, false)
			return []*proof{p}
		}
		if !ok || id.Name == p.fn.result || !(numeric(info.TypeOf(id)) || slice(info.TypeOf(id)) && x.Tok == token.DEFINE) {
			fail(s, "expected numeric binding or immutable slice")
		}
		_, exists := p.m[id.Name]
		if exists != (x.Tok == token.ASSIGN) {
			fail(s, "shadowing or unavailable binding")
		}
		p.m[id.Name] = p.expr(x.Rhs[0], p.m, false)
	case *ast.IncDecStmt:
		id, ok := x.X.(*ast.Ident)
		if !ok || p.m[id.Name] == "" || (!is(info.TypeOf(id), types.Int) && !is(info.TypeOf(id), types.Uint64)) {
			fail(s, "expected known counter")
		}
		op := "bvadd"
		if x.Tok == token.DEC {
			op = "bvsub"
		}
		p.m[id.Name] = "(" + op + " " + p.m[id.Name] + " (_ bv1 64))"
	case *ast.BlockStmt:
		return p.scoped(x)
	case *ast.IfStmt:
		if x.Init != nil {
			fail(s, "if init")
		}
		cond := p.expr(x.Cond, p.m, false)
		yes := p.fork(cond).scoped(x.Body)
		no := p.fork("(not " + cond + ")")
		if x.Else != nil {
			return append(yes, no.step(x.Else)...)
		}
		return append(yes, no)
	case *ast.ForStmt:
		return p.loop(x, nil)
	case *ast.RangeStmt:
		return p.rangeLoop(x)
	case *ast.BranchStmt:
		if x.Label != nil || (x.Tok != token.CONTINUE && x.Tok != token.BREAK) {
			fail(s, "unsupported branch")
		}
		p.edge = x.Tok.String()
	case *ast.ReturnStmt:
		if len(x.Results) != 1 {
			fail(s, "explicit return required")
		}
		v := p.expr(x.Results[0], p.m, false)
		post := maps.Clone(p.initial)
		if p.fn.result != "" {
			post[p.fn.result] = v
			p.m[p.fn.result] = v
		}
		for _, c := range p.fn.post {
			p.prove(s, p.expr(c.e, post, true), p.fn.name+" "+c.text)
		}
		p.edge = "return"
	default:
		fail(s, "unsupported statement")
	}
	return []*proof{p}
}

// Give the visible scalars that may be written fresh symbolic values. The incoming
// terms still denote the old values, never the arbitrary iteration's values.
func (p *proof) loop(x *ast.ForStmt, cur *cursor) []*proof {
	outer := maps.Clone(p.m)
	if x.Init != nil {
		if _, ok := x.Init.(*ast.AssignStmt); !ok {
			fail(x, "loop initializer")
		}
		p.step(x.Init)
	}
	inv, dec, body := header(x.Body.List, true)
	if cur != nil {
		p.m[cur.key] = zero
	}
	if (cur == nil && x.Cond == nil) || len(dec) > 1 {
		fail(x, "expected a condition and at most one decreases")
	}
	for _, c := range inv {
		p.checkClause(c, "initialization")
	}
	written := map[string]bool{}
	collect := func(n ast.Node) bool {
		var lhs ast.Expr
		switch a := n.(type) {
		case *ast.AssignStmt:
			if a.Tok != token.DEFINE {
				lhs = a.Lhs[0]
			}
		case *ast.IncDecStmt:
			lhs = a.X
		}
		if id, ok := lhs.(*ast.Ident); ok {
			written[id.Name] = true
		}
		return true
	}
	ast.Inspect(x.Body, collect)
	if x.Post != nil {
		ast.Inspect(x.Post, collect)
	}
	if cur != nil {
		if written[cur.key] || written[cur.value] {
			fail(x, "range bindings are immutable")
		}
		written[cur.key] = true
	}
	for _, id := range slices.Sorted(maps.Keys(written)) {
		if _, ok := p.m[id]; ok {
			p.m[id] = p.fresh()
		}
	}
	p.abstract = true
	if cur != nil {
		p.facts = append(p.facts, "(bvule "+p.m[cur.key]+" "+cur.source.length+")")
	}
	for _, c := range inv {
		p.facts = append(p.facts, p.expr(c.e, p.m, true))
	}
	var cond string
	if cur != nil {
		cond = "(bvult " + p.m[cur.key] + " " + cur.source.length + ")"
	} else {
		cond = p.expr(x.Cond, p.m, false)
	}
	normal := p.fork("(not " + cond + ")")
	clean(normal.m, outer)
	exits := []*proof{normal}
	entry := p.fork(cond)
	measure := ""
	if len(dec) > 0 {
		measure = entry.expr(dec[0].e, entry.m, true)
	}
	if cur != nil && cur.value != "" {
		entry.prove(x, cond, "range value bounds")
		entry.m[cur.value] = cur.source.load(entry.m[cur.key], cur.elem)
	}
	for _, q := range run([]*proof{entry}, body) {
		switch q.edge {
		case "break", "return", "panic":
			if q.edge == "break" {
				q.edge = ""
			}
			clean(q.m, outer)
			exits = append(exits, q)
		default:
			q.edge = ""
			clean(q.m, p.m)
			if cur != nil {
				q.m[cur.key] = "(bvadd " + q.m[cur.key] + " (_ bv1 64))"
			}
			if x.Post != nil {
				q.step(x.Post)
			}
			if cur != nil {
				q.prove(x, "(bvule "+q.m[cur.key]+" "+cur.source.length+")", "range index preservation")
			}
			for _, c := range inv {
				q.checkClause(c, "preservation")
			}
			if measure != "" {
				next := q.expr(dec[0].e, q.m, true)
				goal := "(bvult " + next + " " + measure + ")"
				if is(info.TypeOf(dec[0].e), types.Int) {
					goal = "(and (bvsge " + measure + " " + zero + ") (bvsge " + next + " " + zero + ") " + goal + ")"
				}
				q.prove(dec[0].e, goal, "strict decrease")
			}
		}
	}
	return exits
}
