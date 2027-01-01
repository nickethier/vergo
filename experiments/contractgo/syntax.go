package main

import (
	"bytes"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"go/types"
	"strings"
)

// Lower only actual annotation tokens to unique expression statements.
// Keep a second, whitespace-erased copy for cmd/compile.
type lexeme struct {
	t           token.Token
	s           string
	offset, end int
}
type annotation struct {
	kind, text string
	pos        token.Position
}

var marks = map[string]annotation{}
var erased []byte

func lower(path string, src []byte) []byte {
	f := token.NewFileSet().AddFile(path, -1, len(src))
	var sc scanner.Scanner
	sc.Init(f, src, func(pos token.Position, msg string) {
		if !strings.Contains(msg, "U+0040") {
			stop(pos, msg)
		}
	}, 0)
	var ts []lexeme
	for {
		pos, t, l := sc.Scan()
		n := len(l)
		if n == 0 {
			n = len(t.String())
		}
		if t == token.SEMICOLON && l == "\n" || t == token.EOF {
			n = 0
		}
		ts = append(ts, lexeme{t, l, f.Offset(pos), f.Offset(pos) + n})
		if t == token.EOF {
			break
		}
	}
	erased = bytes.Clone(src)
	var out bytes.Buffer
	last := 0
	replace := func(lo, hi int, insert string) {
		out.Write(src[last:lo])
		out.WriteString(insert)
		for j := lo; j < hi; j++ {
			if erased[j] != '\n' {
				erased[j] = ' '
			}
		}
		last = hi
	}
	bad := func(i int, why string) { stop(f.Position(f.Pos(ts[i].offset)), "blocked:", why) }
	prefix := "__cg"
	for bytes.Contains(src, []byte(prefix)) {
		prefix += "_"
	}
	for i := 0; i < len(ts)-1; {
		if ts[i].t != token.ILLEGAL || ts[i].s != "@" {
			i++
			continue
		}
		begin := ts[i].offset
		i++
		group := ts[i].s == "contract"
		if group {
			i++
			if ts[i].t != token.LBRACE {
				bad(i, "expected contract block")
			}
			i++
			if ts[i].t == token.RBRACE {
				bad(i, "empty contract")
			}
		}
		for {
			k := ts[i].s
			switch k {
			case "requires", "ensures", "assert", "invariant", "decreases":
			default:
				bad(i, "unknown declaration "+k)
			}
			start := i
			i++
			for ts[i].t != token.SEMICOLON && ts[i].t != token.RBRACE && ts[i].t != token.EOF {
				if ts[i].t == token.ILLEGAL || ts[i].t == token.LBRACE {
					bad(i, "invalid predicate")
				}
				i++
			}
			if i == start+1 {
				bad(start, "empty predicate")
			}
			end := ts[i-1].end
			expr := string(src[ts[start+1].offset:end])
			if _, err := parser.ParseExpr(expr); err != nil {
				bad(start, err.Error())
			}
			name := fmt.Sprintf("%s%d", prefix, len(marks))
			marks[name] = annotation{k, k + " " + expr, f.Position(f.Pos(ts[start].offset))}
			pad := strings.Repeat("\n", bytes.Count(src[begin:ts[start+1].offset], []byte("\n")))
			replace(begin, end, pad+name+"("+expr+")")
			if !group {
				if ts[i].t == token.SEMICOLON && ts[i].s == ";" {
					erased[ts[i].offset] = ' '
				}
				break
			}
			if ts[i].t == token.SEMICOLON {
				i++
			}
			if ts[i].t == token.RBRACE {
				replace(last, ts[i].end, strings.Repeat("\n", bytes.Count(src[last:ts[i].end], []byte("\n"))))
				i++
				if ts[i].t == token.SEMICOLON && ts[i].s == ";" {
					erased[ts[i].offset] = ' '
				}
				break
			}
			if ts[i].t == token.EOF {
				bad(i, "unterminated contract")
			}
			begin = ts[i].offset
		}
	}
	out.Write(src[last:])
	return out.Bytes()
}

func marker(s ast.Stmt) (clause, bool) {
	st, ok := s.(*ast.ExprStmt)
	if !ok {
		return clause{}, false
	}
	call, ok := st.X.(*ast.CallExpr)
	if !ok {
		return clause{}, false
	}
	id, ok := call.Fun.(*ast.Ident)
	if !ok {
		return clause{}, false
	}
	a, ok := marks[id.Name]
	if !ok {
		return clause{}, false
	}
	sourcePositions[call.Args[0]] = a.pos
	return clause{call.Args[0], a.text, a.kind}, true
}
func header(body []ast.Stmt, loop bool) (pre, post []clause, rest []ast.Stmt) {
	for len(body) > 0 {
		c, ok := marker(body[0])
		if !ok || c.kind == "assert" {
			break
		}
		switch {
		case loop && c.kind == "invariant", !loop && c.kind == "requires":
			pre = append(pre, c)
		case loop && c.kind == "decreases", !loop && c.kind == "ensures":
			post = append(post, c)
		default:
			fail(body[0], "invalid clause for scope: "+c.kind)
		}
		body = body[1:]
	}
	return pre, post, body
}
func read(path string, data []byte) []*function {
	f, err := parser.ParseFile(fs, path, lower(path, data), 0)
	check(err)
	markers := "package " + f.Name.Name + "\n"
	for name, a := range marks {
		typ := "bool"
		if a.kind == "decreases" {
			markers += "func " + name + "[T int | uint64](T){}\n"
			continue
		}
		markers += "func " + name + "(" + typ + "){}\n"
	}
	stub, err := parser.ParseFile(fs, "markers.go", markers, 0)
	check(err)
	cfg := types.Config{}
	_, err = cfg.Check("lab", fs, []*ast.File{f, stub}, &info)
	check(err)
	// Reject markers hidden in expression, init, post or non-statement positions.
	count := 0
	ast.Inspect(f, func(n ast.Node) bool {
		if b, ok := n.(*ast.BlockStmt); ok {
			for _, s := range b.List {
				if _, ok := marker(s); ok {
					count++
				}
			}
		}
		return true
	})
	if count != len(marks) {
		stop("blocked: annotation must be a standalone statement")
	}
	var all []*function
	for _, d := range f.Decls {
		x, ok := d.(*ast.FuncDecl)
		if !ok || x.Recv != nil || x.Type.TypeParams != nil || x.Body == nil || x.Name.Name == "_" {
			fail(d, "only ordinary functions")
		}
		fn := &function{types: map[string]types.Type{}, name: x.Name.Name, body: x.Body.List}
		for _, field := range x.Type.Params.List {
			if (!numeric(info.TypeOf(field.Type)) && !slice(info.TypeOf(field.Type))) || len(field.Names) == 0 {
				fail(field, "expected named numeric or slice inputs")
			}
			for _, id := range field.Names {
				if id.Name == "_" {
					fail(id, "blank input")
				}
				fn.types[id.Name] = info.TypeOf(field.Type)
				fn.params = append(fn.params, id.Name)
			}
		}
		if x.Type.Results == nil || len(x.Type.Results.List) != 1 {
			fail(d, "expected one scalar result")
		}
		r := x.Type.Results.List[0]
		fn.resultType = info.TypeOf(r.Type)
		if (!numeric(fn.resultType) && !is(fn.resultType, types.Bool)) || len(r.Names) > 1 {
			fail(r, "expected one scalar result")
		}
		if len(r.Names) == 1 {
			fn.result = r.Names[0].Name
		}
		fn.pre, fn.post, fn.body = header(fn.body, false)
		funcs[fn.name] = fn
		all = append(all, fn)
	}
	return all
}
