package core

import (
	"go/ast"
	"go/parser"
	"go/token"
	"go/types"
	"maps"
	"slices"

	"golang.org/x/tools/go/packages"
	"golang.org/x/tools/go/ssa"
	"golang.org/x/tools/go/ssa/ssautil"
)

// path.Clean writes its result with a lazybuf, which has no memory of its own as
// long as the result is a prefix of the input. It compares a slice with nil to
// find out, and the models of slices have no nil.
//
// So Vergo gives the three methods of a lazybuf other bodies, in which buf always
// holds the bytes written so far. This cannot be seen from outside:
//
//   - append panics if w is no index of the input, with and without memory:
//     either s[w] is checked to exist, or the new slice has the length of s.
//   - Without memory, the first w bytes of the result are those of s, because
//     append only counts bytes that are equal. With memory they are in buf.
//   - A read or a slice beyond the bytes in buf panics here. Clean reads only
//     the byte that it has just taken back, which is still in buf, so its model
//     does not get there.
//
// This holds because Clean is the only function that makes a lazybuf, and because
// of how it uses it. Therefore Vergo compares all code that names the type with
// the source that it knows, and changes nothing if any of it differs. It also
// changes nothing in a package that is itself under proof.

// A pathBuffer is a package with such a type.
type pathBuffer struct {
	path string
	// fields are the fields of a lazybuf.
	fields string
	// known is the source of all functions that use a lazybuf, and of those that
	// they rely on.
	known map[string]string
	// source has the new functions.
	source string
}

var pathBuffers = []pathBuffer{
	{
		path:   "path",
		fields: "struct{s string; buf []byte; w int}",
		known: map[string]string{
			"Clean":  pathClean,
			"index":  `{if b.buf != nil {return b.buf[i]}; return b.s[i]}`,
			"append": `{if b.buf == nil {if b.w < len(b.s) && b.s[b.w] == c {b.w++; return}; b.buf = make([]byte, len(b.s)); copy(b.buf, b.s[:b.w])}; b.buf[b.w] = c; b.w++}`,
			"string": `{if b.buf == nil {return b.s[:b.w]}; return string(b.buf[:b.w])}`,
		},
		source: `
func (b *lazybuf) index(i int) byte { return b.buf[i] }
func (b *lazybuf) append(c byte) { _ = b.s[b.w]; b.buf = append(b.buf[:b.w], c); b.w++ }
func (b *lazybuf) string() string { return string(b.buf[:b.w]) }`,
	},
	{
		path:   "internal/filepathlite",
		fields: "struct{path string; buf []byte; w int; volAndPath string; volLen int}",
		known: map[string]string{
			"Clean":         filepathClean,
			"index":         `{if b.buf != nil {return b.buf[i]}; return b.path[i]}`,
			"append":        `{if b.buf == nil {if b.w < len(b.path) && b.path[b.w] == c {b.w++; return}; b.buf = make([]byte, len(b.path)); copy(b.buf, b.path[:b.w])}; b.buf[b.w] = c; b.w++}`,
			"string":        `{if b.buf == nil {return b.volAndPath[:b.volLen+b.w]}; return b.volAndPath[:b.volLen] + string(b.buf[:b.w])}`,
			"FromSlash":     "{if Separator == '/' {return path}; return replaceStringByte(path, '/', Separator)}",
			"ToSlash":       "{if Separator == '/' {return path}; return replaceStringByte(path, Separator, '/')}",
			"postClean":     `{}`,
			"prepend":       `{b.buf = slices.Insert(b.buf, 0, prefix...); b.w += len(prefix)}`, // Clean does not use it
			"volumeNameLen": `{return 0}`,                                                       // not on Windows
		},
		source: `
func (b *lazybuf) index(i int) byte { return b.buf[i] }
func FromSlash(path string) string { return path } // Separator is a slash.
func ToSlash(path string) string { return path }
func (b *lazybuf) append(c byte) { _ = b.path[b.w]; b.buf = append(b.buf[:b.w], c); b.w++ }
func (b *lazybuf) string() string { return string(b.buf[:b.w]) }`,
	},
}

// allPackages makes the SSA program for ps.
func allPackages(ps []*packages.Package) (*ssa.Program, []*ssa.Package) {
	packages.Visit(ps, nil, func(p *packages.Package) {
		i := slices.IndexFunc(pathBuffers, func(b pathBuffer) bool { return b.path == p.PkgPath })
		if i < 0 || slices.Contains(ps, p) || p.Types == nil || p.TypesInfo == nil {
			return
		}
		pathBuffers[i].replace(p)
	})
	return ssautil.AllPackages(ps, 0)
}

// replace changes the methods in the syntax of p, if p has the known source.
func (b pathBuffer) replace(p *packages.Package) {
	name, ok := p.Types.Scope().Lookup("lazybuf").(*types.TypeName)
	if !ok || types.TypeString(name.Type().Underlying(), nil) != b.fields {
		return
	}
	decls := map[string]*ast.FuncDecl{}
	found := 0
	for _, file := range p.Syntax {
		for _, d := range file.Decls {
			if f, ok := d.(*ast.FuncDecl); ok && f.Body != nil {
				if want, ok := b.known[f.Name.Name]; ok {
					if sourceKey(f.Body) != builderKey(want) {
						return
					}
					decls[f.Name.Name] = f
					found++
				}
			}
		}
	}
	if found != len(b.known) {
		return
	}
	for id, o := range p.TypesInfo.Uses {
		if o == types.Object(name) && !slices.ContainsFunc(slices.Collect(maps.Values(decls)), func(f *ast.FuncDecl) bool { return f.Pos() <= id.Pos() && id.Pos() < f.End() }) {
			return
		}
	}
	fset := p.Fset
	file, err := parser.ParseFile(fset, "path.go", "package "+p.Types.Name()+"\n"+b.source, parser.SkipObjectResolution)
	if err != nil {
		panic(err) // The source is a constant.
	}
	// The bodies are checked as functions of a lazybuf in a package with the same
	// path, which may use its fields.
	pkg := types.NewPackage(p.Types.Path(), p.Types.Name())
	pkg.Scope().Insert(types.NewTypeName(token.NoPos, pkg, "lazybuf", name.Type()))
	var bodies []*ast.FuncDecl
	for _, d := range file.Decls {
		f := d.(*ast.FuncDecl)
		if f.Recv != nil {
			f.Type.Params.List = append(f.Recv.List, f.Type.Params.List...)
			f.Recv = nil
		}
		f.Name.Name = "lazybuf_" + f.Name.Name
		bodies = append(bodies, f)
	}
	shared := *p.TypesInfo // The checker sets InitOrder, which stays that of p.
	if err := types.NewChecker(&types.Config{}, fset, pkg, &shared).Files([]*ast.File{file}); err != nil {
		panic(err)
	}
	info := p.TypesInfo
	for _, f := range bodies {
		decl := decls[f.Name.Name[len("lazybuf_"):]]
		own := map[types.Object]types.Object{}
		from := decl.Type.Params.List
		if decl.Recv != nil {
			from = append(slices.Clone(decl.Recv.List), from...)
		}
		for i, field := range f.Type.Params.List {
			own[info.Defs[field.Names[0]]] = info.Defs[from[i].Names[0]]
		}
		ast.Inspect(f.Body, func(n ast.Node) bool {
			if id, ok := n.(*ast.Ident); ok && own[info.Uses[id]] != nil {
				info.Uses[id] = own[info.Uses[id]]
			}
			return true
		})
		decl.Body = f.Body
	}
}

const pathClean = `{
	if path == "" {
		return "."
	}
	rooted := path[0] == '/'
	n := len(path)
	out := lazybuf{s: path}
	r, dotdot := 0, 0
	if rooted {
		out.append('/')
		r, dotdot = 1, 1
	}
	for r < n {
		switch {
		case path[r] == '/':
			r++
		case path[r] == '.' && (r+1 == n || path[r+1] == '/'):
			r++
		case path[r] == '.' && path[r+1] == '.' && (r+2 == n || path[r+2] == '/'):
			r += 2
			switch {
			case out.w > dotdot:
				out.w--
				for out.w > dotdot && out.index(out.w) != '/' {
					out.w--
				}
			case !rooted:
				if out.w > 0 {
					out.append('/')
				}
				out.append('.')
				out.append('.')
				dotdot = out.w
			}
		default:
			if rooted && out.w != 1 || !rooted && out.w != 0 {
				out.append('/')
			}
			for ; r < n && path[r] != '/'; r++ {
				out.append(path[r])
			}
		}
	}
	if out.w == 0 {
		return "."
	}
	return out.string()
}`

const filepathClean = `{
	originalPath := path
	volLen := volumeNameLen(path)
	path = path[volLen:]
	if path == "" {
		if volLen > 1 && IsPathSeparator(originalPath[0]) && IsPathSeparator(originalPath[1]) {
			return FromSlash(originalPath)
		}
		return originalPath + "."
	}
	rooted := IsPathSeparator(path[0])
	n := len(path)
	out := lazybuf{path: path, volAndPath: originalPath, volLen: volLen}
	r, dotdot := 0, 0
	if rooted {
		out.append(Separator)
		r, dotdot = 1, 1
	}
	for r < n {
		switch {
		case IsPathSeparator(path[r]):
			r++
		case path[r] == '.' && (r+1 == n || IsPathSeparator(path[r+1])):
			r++
		case path[r] == '.' && path[r+1] == '.' && (r+2 == n || IsPathSeparator(path[r+2])):
			r += 2
			switch {
			case out.w > dotdot:
				out.w--
				for out.w > dotdot && !IsPathSeparator(out.index(out.w)) {
					out.w--
				}
			case !rooted:
				if out.w > 0 {
					out.append(Separator)
				}
				out.append('.')
				out.append('.')
				dotdot = out.w
			}
		default:
			if rooted && out.w != 1 || !rooted && out.w != 0 {
				out.append(Separator)
			}
			for ; r < n && !IsPathSeparator(path[r]); r++ {
				out.append(path[r])
			}
		}
	}
	if out.w == 0 {
		out.append('.')
	}
	postClean(&out)
	return FromSlash(out.string())
}`
