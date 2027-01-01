package main

import (
	"go/ast"
	"go/token"
	"go/types"
	"strconv"
)

// Model a captured slice header and a private index. A visible index denotes
// the header position (including len at exit); values only exist in the body.
type cursor struct {
	source     view
	key, value string
	elem       types.Type
}

func (p *proof) rangeLoop(x *ast.RangeStmt) []*proof {
	if x.Key != nil && x.Tok != token.DEFINE {
		fail(x, "range requires fresh variables")
	}
	c := &cursor{source: p.descriptor(x.X, p.m, false), elem: info.TypeOf(x.X).(*types.Slice).Elem()}
	name := func(e ast.Expr) string {
		if e == nil {
			return ""
		}
		id, ok := e.(*ast.Ident)
		if !ok {
			fail(e, "range binding")
		}
		if id.Name == "_" {
			return ""
		}
		if _, ok := p.m[id.Name]; ok || id.Name == p.fn.result {
			fail(id, "range shadowing")
		}
		return id.Name
	}
	c.key = name(x.Key)
	c.value = name(x.Value)
	if c.key == "" {
		c.key = "@" + strconv.Itoa(int(x.Pos()))
	}
	return p.loop(&ast.ForStmt{For: x.For, Body: x.Body}, c)
}
