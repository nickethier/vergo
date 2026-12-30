package core

import (
	"fmt"
	"go/ast"
	"go/token"
	"go/types"
	"strings"
)

// Three functions of the library read from a reader in a loop or look at types
// at run time. For a reader of bytes in memory, the new code has a short form of
// each:
//
//   - io.ReadFull(r, p) returns the next len(p) bytes, or what is left and an
//     error. Its source and that of each method Read are the known ones, and with
//     them, one call of Read gets everything.
//   - io.ReadAll(r) returns what is left. A named assumption says so, and proofs in
//     stdlib/io/readall support it.
//   - binary.Read(r, order, &x) is io.ReadFull and, for a number, the statement
//     that the source has for its type. For the fields of a struct, a named
//     assumption says that it does this one field after the other.
//
// A reader of this kind is a bytes.Reader or a strings.Reader, an
// io.LimitedReader of one, or a struct whose method Read only calls the method of
// one in a field.

// readerSources are the functions that the short forms stand for.
var readerSources = map[string]string{
	"io.ReadFull":              `{return ReadAtLeast(r, buf, len(buf))}`,
	"io.ReadAtLeast":           `{if len(buf) < min {return 0, ErrShortBuffer}; for n < min && err == nil {var nn int; nn, err = r.Read(buf[n:]); n += nn}; if n >= min {err = nil} else if n > 0 && err == EOF {err = ErrUnexpectedEOF}; return}`,
	"(*io.LimitedReader).Read": `{if l.N <= 0 {return 0, EOF}; if int64(len(p)) > l.N {p = p[0:l.N]}; n, err = l.R.Read(p); l.N -= int64(n); return}`,
}

// binaryRead is the start of binary.Read, which handles numbers.
const binaryRead = `if n, _ := intDataSize(data); n != 0 {bs := make([]byte, n); if _, err := io.ReadFull(r, bs); err != nil {return err}; if decodeFast(bs, order, data) {return nil}}`

const (
	limitedStand = "vergoReadLimited"
	restStand    = "vergoReadRest"
	structStand  = "vergoReadStruct"
)

// knowsSource reports whether f has the source in readerSources.
func (t *sourceTable) knowsSource(f *types.Func) bool {
	_, decl := t.declaration(f)
	want := readerSources[f.FullName()]
	return decl != nil && want != "" && sourceKey(decl.Body) == builderKey(want)
}

// memory describes a reader of the kind above.
type memory struct {
	path    []int     // the fields that lead to the reader below, or to itself
	form    form      // of what path leads to
	reader  bool      // It is a bytes.Reader or a strings.Reader.
	text    bool      // It is a strings.Reader.
	limited bool      // It is an io.LimitedReader.
	pos     token.Pos // for messages
}

// memoryOf looks at the method Read of a value with the form f.
func (u *handedUnit) memoryOf(f form, pos token.Pos) memory {
	out := memory{pos: pos}
	for range 8 {
		dynamic := f.t
		if f.kind == stateForm {
			dynamic = types.NewPointer(f.t)
		}
		if f.kind != stateForm && f.kind != structForm {
			break
		}
		o, path, _ := types.LookupFieldOrMethod(dynamic, true, nil, "Read")
		read, ok := o.(*types.Func)
		if !ok {
			break
		}
		for _, i := range path[:len(path)-1] {
			if f.kind == stateForm {
				f = f.pointee()
			}
			f = f.field(i)
			out.path = append(out.path, i)
		}
		if types.IsInterface(read.Signature().Recv().Type()) {
			continue // An embedded reader.
		}
		out.form = f
		if named := memoryReader(types.NewPointer(f.t)); named != nil && f.layout != nil {
			if u.h.table.readFunction(u.h.prog.Fset, named) == nil {
				break
			}
			out.reader, out.text = true, named.Obj().Pkg().Path() == "strings"
			return out
		}
		if read.FullName() == "(*io.LimitedReader).Read" {
			if !u.h.table.knowsSource(read) {
				break
			}
			out.limited = true
			return out
		}
		field := u.h.table.passesOn(read)
		if field == nil {
			break
		}
		if f.kind == stateForm {
			f = f.pointee()
		}
		s := structOf(f.t)
		for i := range s.NumFields() {
			if s.Field(i) == field {
				f = f.field(i)
				out.path = append(out.path, i)
				break
			}
		}
	}
	u.fail(pos, "reader whose method Read is not a known one")
	return out
}

// passesOn returns the field x if the method is {return r.x.Read(p)}.
func (t *sourceTable) passesOn(f *types.Func) *types.Var {
	src, decl := t.declaration(f)
	if decl == nil || len(decl.Body.List) != 1 || decl.Recv == nil || len(decl.Recv.List[0].Names) != 1 || len(decl.Type.Params.List) != 1 || len(decl.Type.Params.List[0].Names) != 1 {
		return nil
	}
	ret, ok := decl.Body.List[0].(*ast.ReturnStmt)
	if !ok || len(ret.Results) != 1 {
		return nil
	}
	call, ok := ret.Results[0].(*ast.CallExpr)
	if !ok || len(call.Args) != 1 {
		return nil
	}
	sel, ok := call.Fun.(*ast.SelectorExpr)
	if !ok || sel.Sel.Name != "Read" {
		return nil
	}
	field, ok := sel.X.(*ast.SelectorExpr)
	if !ok {
		return nil
	}
	recv, ok := field.X.(*ast.Ident)
	arg, ok2 := call.Args[0].(*ast.Ident)
	if !ok || !ok2 || src.info.Uses[recv] != src.info.Defs[decl.Recv.List[0].Names[0]] || src.info.Uses[arg] != src.info.Defs[decl.Type.Params.List[0].Names[0]] {
		return nil
	}
	s := src.info.Selections[field]
	if s == nil || s.Kind() != types.FieldVal || len(s.Index()) != 1 {
		return nil
	}
	v, _ := s.Obj().(*types.Var)
	return v
}

// pathText writes field names.
func pathText(f form, path []int) string {
	out := ""
	for _, i := range path {
		if f.kind == stateForm {
			f = f.pointee()
		}
		out += "." + structOf(f.t).Field(i).Name()
		f = f.field(i)
	}
	return out
}

// next returns the name of a function that takes n bytes from a reader:
//
//	func next(r reader, n int) (part []byte, err error, out reader)
//
// With an error, part has the bytes that were left.
func (u *handedUnit) next(f form, pos token.Pos) string {
	key := "next " + f.key(u.h)
	if name := u.h.stands[key]; name != "" {
		return name
	}
	m := u.memoryOf(f, pos)
	name := u.h.name("next")
	at := "r" + pathText(f, m.path)
	var body string
	eof, unexpected := u.libraryError("EOF", pos), u.libraryError("ErrUnexpectedEOF", pos)
	if m.reader {
		part := "rest"
		if m.text {
			part = "[]byte(rest)"
		}
		first := "rest[:n]"
		if m.text {
			first = "[]byte(rest[:n])"
		}
		body = fmt.Sprintf(`	if %[1]s.i >= int64(len(%[1]s.s)) {
		return nil, %[2]s, r
	}
	rest := %[1]s.s[%[1]s.i:]
	%[1]s.prevRune = -1
	if len(rest) < n {
		%[1]s.i = int64(len(%[1]s.s))
		return %[4]s, %[3]s, r
	}
	%[1]s.i += int64(n)
	return %[5]s, nil, r
`, at, eof, unexpected, part, first)
	} else {
		inner := m.form
		if inner.kind == stateForm {
			inner = inner.pointee()
		}
		inner = inner.field(0)
		below := u.next(inner, pos)
		body = fmt.Sprintf(`	if %[1]s.N <= 0 {
		return nil, %[2]s, r
	}
	if int64(n) <= %[1]s.N {
		part, err, in := %[4]s(%[1]s.R, n)
		%[1]s.R = in
		%[1]s.N -= int64(len(part))
		return part, err, r
	}
	part, err, in := %[4]s(%[1]s.R, int(%[1]s.N))
	%[1]s.R = in
	%[1]s.N -= int64(len(part))
	if err == nil {
		err = %[3]s
	}
	return part, err, r
`, at, eof, unexpected, below)
	}
	u.h.stand(key, name, fmt.Sprintf("func %s(r %s, n int) ([]byte, error, %s) {\n\tif n == 0 {\n\t\treturn nil, nil, r\n\t}\n%s}\n", name, u.h.text(f), u.h.text(f), body))
	return name
}

func (h *handed) stand(key, name, text string) {
	if h.stands == nil {
		h.stands = map[string]string{}
	}
	h.stands[key] = name
	h.decls = append(h.decls, text)
}

// rest returns the name of a function that takes all bytes from a reader, or at
// most n if limit is set:
//
//	func rest(r reader) (part []byte, out reader)
//	func rest(r reader, n int64) (part []byte, out reader)
func (u *handedUnit) rest(f form, limit bool, pos token.Pos) string {
	key := fmt.Sprint("rest ", limit, f.key(u.h))
	if name := u.h.stands[key]; name != "" {
		return name
	}
	m := u.memoryOf(f, pos)
	base := restStand
	if limit || m.limited {
		base = limitedStand
	}
	name := u.h.name(base)
	at := "r" + pathText(f, m.path)
	extra := ""
	if limit {
		extra = ", n int64"
	}
	var body string
	if m.reader {
		open, end := "", ""
		if m.text {
			open, end = "[]byte(", ")"
		}
		test := ""
		if limit {
			test = "n <= 0 || "
		}
		body = fmt.Sprintf("\tif %[2]s%[1]s.i >= int64(len(%[1]s.s)) {\n\t\treturn nil, r\n\t}\n\trest := %[1]s.s[%[1]s.i:]\n\t%[1]s.prevRune = -1\n", at, test)
		if limit {
			body += fmt.Sprintf("\tif int64(len(rest)) > n {\n\t\t%[1]s.i += n\n\t\treturn %[2]srest[:n]%[3]s, r\n\t}\n", at, open, end)
		}
		body += fmt.Sprintf("\t%[1]s.i = int64(len(%[1]s.s))\n\treturn %[2]srest%[3]s, r\n", at, open, end)
	} else {
		inner := m.form
		if inner.kind == stateForm {
			inner = inner.pointee()
		}
		below := u.rest(inner.field(0), true, pos)
		n := at + ".N"
		if limit {
			n = "min(n, " + n + ")"
		}
		body = fmt.Sprintf("\tpart, in := %[2]s(%[1]s.R, %[3]s)\n\t%[1]s.R = in\n\t%[1]s.N -= int64(len(part))\n\treturn part, r\n", at, below, n)
	}
	u.h.stand(key, name, fmt.Sprintf("func %s(r %s%s) ([]byte, %s) {\n%s}\n", name, u.h.text(f), extra, u.h.text(f), body))
	return name
}

// libraryError names an error variable of package io.
func (u *handedUnit) libraryError(name string, pos token.Pos) string {
	for p := range u.h.table.packages {
		if p.Path() == "io" {
			if o := p.Scope().Lookup(name); o != nil {
				return u.h.object(o)
			}
		}
	}
	u.fail(pos, "io.%s", name)
	return ""
}

// knownCall writes a call of a function that has a short form.
func (u *handedUnit) knownCall(x *ast.CallExpr, fn *types.Func) ([]held, bool) {
	switch fn.FullName() {
	case "io.ReadFull", "io.ReadAll", "encoding/binary.Read":
	default:
		return nil, false
	}
	start := len(u.accesses)
	steady := u.steady
	u.steady = true
	defer func() { u.steady = steady }()
	arg := func(i int) handedArg {
		return handedArg{u.peek(x.Args[i]), fn.Signature().Params().At(i).Type(), x.Args[i]}
	}
	r := arg(0)
	pos := x.Pos()
	f, text := u.bind(&r.held, r.t, pos)
	if f.kind != stateForm && f.kind != structForm {
		u.fail(pos, "%s of a reader whose type is not known", fn.FullName())
	}
	errorType := plain(types.Universe.Lookup("error").Type())
	list := plain(byteSlice)
	switch fn.Name() {
	case "ReadAll":
		name := u.rest(f, false, pos)
		part, back := u.h.name("part"), u.h.name("r")
		u.seal(start)
		u.line("%s, %s := %s(%s)", part, back, name, text)
		u.handBack(&r, back, pos)
		u.h.lent = u.h.lent || !u.h.copies
		value := part
		if u.h.copies {
			value = u.h.copyOf("[]byte", part)
		}
		return []held{{text: u.temp(value), form: list, fresh: true, nonNil: true}, {text: "nil", form: errorType, null: true}}, true
	case "ReadFull":
		full, _ := fn.Pkg().Scope().Lookup("ReadAtLeast").(*types.Func)
		if full == nil || !u.h.table.knowsSource(fn) || !u.h.table.knowsSource(full) {
			u.fail(pos, "io.ReadFull of this Go release")
		}
		p := arg(1)
		u.seal(start)
		u.checkFill(&p, nil, 0)
		size := "len(" + p.text + ")"
		if p.null {
			size = "0"
		}
		part, err := u.readNext(&r, f, text, size, pos)
		n := u.h.name("n")
		u.line("%s := len(%s)", n, part)
		if p.at != nil || p.window != nil {
			fill := u.aside(func() { u.fill(&p, part) })
			onError := fmt.Sprintf("%s = append(append([]byte(nil), %s...), %s[%s:]...)\n", part, part, p.text, n)
			onDone := ""
			if u.h.copies {
				onDone = part + " = " + u.h.copyOf("[]byte", part) + "\n"
			}
			u.write(x, p.base().slot, err, onError+fill, onDone+fill)
		}
		return []held{{text: n, form: plain(types.Typ[types.Int])}, {text: err, form: errorType}}, true
	}
	return []held{u.binaryRead(x, fn, &r, f, text, arg(1), start)}, true
}

// readNext takes size bytes from the reader r.
func (u *handedUnit) readNext(r *handedArg, f form, text, size string, pos token.Pos) (part, err string) {
	name := u.next(f, pos)
	part, err = u.h.name("part"), u.h.name("err")
	back := u.h.name("r")
	u.line("%s, %s, %s := %s(%s, %s)", part, err, back, name, text, size)
	u.handBack(r, back, pos)
	u.h.lent = u.h.lent || !u.h.copies
	return part, err
}

func (u *handedUnit) binaryRead(x *ast.CallExpr, fn *types.Func, r *handedArg, f form, text string, order handedArg, start int) held {
	pos := x.Pos()
	of, _ := u.bind(&order.held, order.t, pos)
	if of.kind != knownForm || of.known == nil {
		u.fail(pos, "binary.Read with a byte order that is not known")
	}
	if !u.h.table.knowsBinary(fn) {
		u.fail(pos, "binary.Read of this Go release")
	}
	full, _ := importOf(fn.Pkg(), "io").Scope().Lookup("ReadFull").(*types.Func)
	least, _ := importOf(fn.Pkg(), "io").Scope().Lookup("ReadAtLeast").(*types.Func)
	if full == nil || least == nil || !u.h.table.knowsSource(full) || !u.h.table.knowsSource(least) {
		u.fail(pos, "io.ReadFull of this Go release")
	}
	data := u.peek(x.Args[2])
	errorType := plain(types.Universe.Lookup("error").Type())
	if data.form.kind == plainForm && types.Identical(data.form.t, byteSlice) {
		p := handedArg{data, byteSlice, x.Args[2]}
		u.seal(start)
		u.checkFill(&p, nil, 0)
		part, err := u.readNext(r, f, text, "len("+p.text+")", pos)
		if p.at != nil || p.window != nil {
			value := part
			if u.h.copies {
				value = u.h.copyOf("[]byte", part)
			}
			// With an error, binary.Read changes nothing.
			onDone := u.aside(func() { u.fill(&p, u.temp(value)) })
			u.write(x, p.base().slot, err, "", onDone)
		}
		return held{text: err, form: errorType}
	}
	if data.form.kind != stateForm || data.at == nil {
		u.fail(pos, "binary.Read into this value")
	}
	u.seal(start)
	target := data.form.pointee()
	size := u.size(target.t, pos)
	order1 := u.h.object(of.known)
	number, isNumber := target.t.(*types.Basic)
	if !isNumber && structOf(target.t) == nil {
		u.fail(pos, "binary.Read into this value")
	}
	if isNumber && !u.h.table.decodes(fn, number, size) {
		u.fail(pos, "binary.Read of this Go release")
	}
	part, err := u.readNext(r, f, text, fmt.Sprint(size), pos)
	var value string
	if isNumber {
		value = u.decode(target, part, order1, 0, size, pos)
	} else {
		name := u.h.name(structStand)
		u.h.decls = append(u.h.decls, fmt.Sprintf("func %s(b []byte) %s {\n\treturn %s\n}\n", name, u.h.text(target), u.decode(target, "b", order1, 0, size, pos)))
		value = name + "(" + part + ")"
	}
	u.write(x, data.at.slot, err, "", fmt.Sprintf("%s = %s\n", data.at.text, value))
	u.kill(data.at)
	u.change(data.at, true, pos)
	return held{text: err, form: errorType}
}

func importOf(p *types.Package, path string) *types.Package {
	for _, q := range p.Imports() {
		if q.Path() == path {
			return q
		}
	}
	return types.NewPackage(path, path)
}

// size is the number of bytes that a value of fixed size has in binary form.
func (u *handedUnit) size(t types.Type, pos token.Pos) int64 {
	switch x := t.Underlying().(type) {
	case *types.Basic:
		switch x.Kind() {
		case types.Bool, types.Int8, types.Uint8:
			return 1
		case types.Int16, types.Uint16:
			return 2
		case types.Int32, types.Uint32:
			return 4
		case types.Int64, types.Uint64:
			return 8
		}
	case *types.Array:
		if x.Len() <= 64 && x.Len() > 0 {
			return x.Len() * u.size(x.Elem(), pos)
		}
	case *types.Struct:
		n := int64(0)
		for v := range x.Fields() {
			if v.Name() == "_" || !v.Exported() {
				u.fail(pos, "binary.Read of a struct with a field that it can't set")
			}
			n += u.size(v.Type(), pos)
		}
		if n > 0 {
			return n
		}
	}
	u.fail(pos, "binary.Read of this type")
	return 0
}

// decode writes the value of the form f whose bytes start at b[from].
func (u *handedUnit) decode(f form, b, order string, from, size int64, pos token.Pos) string {
	switch x := f.t.Underlying().(type) {
	case *types.Basic:
		name := u.h.typeName(f.t)
		one := fmt.Sprintf("%s[%d]", b, from)
		width := fmt.Sprint(size * 8)
		part := fmt.Sprintf("%s[%d:%d]", b, from, from+size)
		if _, whole := f.t.(*types.Basic); whole && from == 0 && !strings.HasPrefix(b, "b") {
			part = b
		}
		switch {
		case x.Kind() == types.Bool:
			return name + "(" + one + " != 0)"
		case size == 1:
			return name + "(" + one + ")"
		}
		return name + "(" + order + ".Uint" + width + "(" + part + "))"
	case *types.Array:
		n := size / x.Len()
		var parts []string
		for i := range x.Len() {
			parts = append(parts, u.decode(plain(x.Elem()), b, order, from+i*n, n, pos))
		}
		if f.kind == listForm {
			return u.h.text(f) + "{" + strings.Join(parts, ", ") + "}"
		}
		return u.h.typeName(f.t) + "{" + strings.Join(parts, ", ") + "}"
	case *types.Struct:
		var parts []string
		for i := range x.NumFields() {
			n := u.size(x.Field(i).Type(), pos)
			field := f.field(i)
			if field.kind == knownForm || field.kind == stateForm {
				u.fail(pos, "binary.Read of this type")
			}
			parts = append(parts, x.Field(i).Name()+": "+u.decode(field, b, order, from, n, pos))
			from += n
		}
		return u.h.text(f) + "{" + strings.Join(parts, ", ") + "}"
	}
	u.fail(pos, "binary.Read of this type")
	return ""
}

// knowsBinary reports whether binary.Read starts like binaryRead.
func (t *sourceTable) knowsBinary(f *types.Func) bool {
	_, decl := t.declaration(f)
	return decl != nil && len(decl.Body.List) != 0 && sourceKey(&ast.BlockStmt{List: decl.Body.List[:1]}) == builderKey("{"+binaryRead+"}")
}

// decodes reports whether the source of encoding/binary reads a number of the
// type t as decode writes it.
func (t *sourceTable) decodes(read *types.Func, b *types.Basic, size int64) bool {
	number := fmt.Sprintf("Uint%d", size*8)
	want := "*data = " + b.Name() + "(order." + number + "(bs))"
	switch {
	case b.Kind() == types.Bool:
		want = "*data = bs[0] != 0"
	case b.Kind() == types.Uint8:
		want = "*data = bs[0]"
	case b.Kind() == types.Int8:
		want = "*data = int8(bs[0])"
	case b.Info()&types.IsUnsigned != 0:
		want = "*data = order." + number + "(bs)"
	}
	name := types.Typ[b.Kind()].Name()
	return t.caseOf(read, "decodeFast", name) == builderKey("{"+want+"}") &&
		t.caseOf(read, "intDataSize", name) == builderKey(fmt.Sprintf("{return %d, nil}", size))
}

// caseOf returns the statements that the type switch of a function has for *name.
func (t *sourceTable) caseOf(read *types.Func, function, name string) string {
	f, _ := read.Pkg().Scope().Lookup(function).(*types.Func)
	if f == nil {
		return ""
	}
	_, decl := t.declaration(f)
	if decl == nil {
		return ""
	}
	out := ""
	ast.Inspect(decl.Body, func(n ast.Node) bool {
		c, ok := n.(*ast.CaseClause)
		if !ok {
			return true
		}
		for _, e := range c.List {
			if star, ok := e.(*ast.StarExpr); ok {
				if id, ok := star.X.(*ast.Ident); ok && id.Name == name {
					out = sourceKey(&ast.BlockStmt{List: c.Body})
				}
			}
		}
		return false
	})
	return out
}

// handBack gives the argument a its new value.
func (u *handedUnit) handBack(a *handedArg, name string, pos token.Pos) {
	if a.at != nil {
		u.line("%s = %s", a.at.text, name)
		u.kill(a.at)
		a.at.slot.root().handed = true
		u.change(a.at, a.at.through || a.at.form.kind == stateForm, pos)
		return
	}
	for _, m := range a.moves {
		m.slot.gone, m.slot.handed = false, true
		u.line("%s = %s%s", m.slot.text, name, m.path)
		at := &handedPlace{slot: m.slot, text: m.slot.text, form: m.slot.form}
		u.kill(at)
		u.change(at, true, pos)
	}
}
