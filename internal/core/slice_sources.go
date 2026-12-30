package core

import (
	"bytes"
	"go/ast"
	"go/parser"
	"go/token"
	"strings"
)

// slices.Insert asks for the capacity of its argument, and works in place or in
// new memory depending on the answer. slices.Compact moves elements down in the
// same loop in which it reads them. The model of a slice is the list of its
// elements, which has no capacity.
//
// So Vergo gives these functions other bodies, with the same result:
//
//   - Insert returns s[:i], v and s[i:], one after the other, in every branch.
//     It takes care that v can share memory with s. The new body copies s[i:]
//     first. After that, append moves v as if it had a copy.
//   - Compact and CompactFunc keep the first element, and each one that differs
//     from the one before it in the argument. They write only to places that
//     they have read twice already, so that both elements of a comparison are
//     those of the argument.
//
// What happens to the argument matters too. Go may overwrite the elements of s from
// i on, or in the case of Compact all of them. The new bodies append to a shorter
// part of s, and Vergo assumes that such an append overwrites what follows.
// checkOwnedSlices then rejects code that reads these elements later.
//
// The targets slices-insert and slices-compact-func in stdlib, and those whose names
// end in -short, show that the new bodies give the same result. They are about a copy
// of Go's code with small edits, for one type of element, so reports still say that
// Vergo assumes it, see erasedSlices. Vergo compares the source of each function with
// the one that it knows, and changes nothing if one differs or if package slices is
// itself under proof.
var sliceSources = map[string]struct{ known, body string }{
	"Insert": {known: `{
	_ = s[i:]

	m := len(v)
	if m == 0 {
		return s
	}
	n := len(s)
	if i == n {
		return append(s, v...)
	}
	if n+m > cap(s) {
		s2 := append(s[:i], make(S, n+m-i)...)
		copy(s2[i:], v)
		copy(s2[i+m:], s[i:])
		return s2
	}
	s = s[:n+m]
	if !overlaps(v, s[i+m:]) {
		copy(s[i+m:], s[i:])
		copy(s[i:], v)
		return s
	}
	copy(s[n:], v)
	rotateRight(s[i:], m)
	return s
}`, body: `{
	vergoOld := append(S(nil), s[i:]...)
	return append(append(s[:i], v...), vergoOld...)
}`},
	"Compact": {known: `{
	if len(s) < 2 {
		return s
	}
	for k := 1; k < len(s); k++ {
		if s[k] == s[k-1] {
			s2 := s[k:]
			for k2 := 1; k2 < len(s2); k2++ {
				if s2[k2] != s2[k2-1] {
					s[k] = s2[k2]
					k++
				}
			}

			clear(s[k:])
			return s[:k]
		}
	}
	return s
}`, body: `{
	vergoOld := append(S(nil), s...)
	s = s[:0]
	for i, x := range vergoOld {
		if i == 0 || x != vergoOld[i-1] {
			s = append(s, x)
		}
	}
	return s
}`},
	"CompactFunc": {known: `{
	if len(s) < 2 {
		return s
	}
	for k := 1; k < len(s); k++ {
		if eq(s[k], s[k-1]) {
			s2 := s[k:]
			for k2 := 1; k2 < len(s2); k2++ {
				if !eq(s2[k2], s2[k2-1]) {
					s[k] = s2[k2]
					k++
				}
			}

			clear(s[k:])
			return s[:k]
		}
	}
	return s
}`, body: `{
	vergoOld := append(S(nil), s...)
	s = s[:0]
	for i, x := range vergoOld {
		if i == 0 || !eq(x, vergoOld[i-1]) {
			s = append(s, x)
		}
	}
	return s
}`},
}

// sliceHelpers are the functions that Insert relies on.
var sliceHelpers = map[string]string{
	"rotateLeft":  `{ Reverse(s[:r]); Reverse(s[r:]); Reverse(s) }`,
	"rotateRight": `{ rotateLeft(s, len(s)-r) }`,
	"Reverse": `{
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
}`,
	"overlaps": `{
	if len(a) == 0 || len(b) == 0 {
		return false
	}
	elemSize := unsafe.Sizeof(a[0])
	if elemSize == 0 {
		return false
	}
	return uintptr(unsafe.Pointer(&a[0])) <= uintptr(unsafe.Pointer(&b[len(b)-1]))+(elemSize-1) &&
		uintptr(unsafe.Pointer(&b[0])) <= uintptr(unsafe.Pointer(&a[len(a)-1]))+(elemSize-1)
}`,
}

const slicePackage = "slices"

// trustedSlices reports whether node is a function with one of the new bodies, or
// a copy of one. Their first statement declares a variable with a name of its own.
func trustedSlices(node ast.Node) bool {
	f, ok := node.(*ast.FuncDecl)
	if !ok || f.Body == nil || len(f.Body.List) == 0 {
		return false
	}
	set, ok := f.Body.List[0].(*ast.AssignStmt)
	if !ok || len(set.Lhs) != 1 {
		return false
	}
	name, ok := set.Lhs[0].(*ast.Ident)
	return ok && name.Name == "vergoOld"
}

// editedSlices returns the source of package slices with the new bodies, or src
// itself. What follows a body stays on its line.
func editedSlices(src []byte) []byte {
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "slices.go", src, parser.SkipObjectResolution)
	if err != nil {
		return src
	}
	var bodies []*ast.FuncDecl
	helpers := 0
	for _, d := range file.Decls {
		f, ok := d.(*ast.FuncDecl)
		if !ok || f.Recv != nil || f.Body == nil {
			continue
		}
		key := sourceKey(f.Body)
		if want, ok := sliceHelpers[f.Name.Name]; ok && key == builderKey(want) {
			helpers++
		}
		if source, ok := sliceSources[f.Name.Name]; ok && key == builderKey(source.known) {
			bodies = append(bodies, f)
		}
	}
	if helpers != len(sliceHelpers) || len(bodies) != len(sliceSources) {
		return src
	}
	var out []byte
	at := 0
	for _, f := range bodies {
		from, to := fset.Position(f.Body.Pos()).Offset, fset.Position(f.Body.End()).Offset
		body := sliceSources[f.Name.Name].body
		lines := bytes.Count(src[from:to], []byte("\n")) - strings.Count(body, "\n")
		out = append(append(out, src[at:from]...), strings.TrimSuffix(body, "}")...)
		out = append(append(out, strings.Repeat("\n", max(0, lines))...), '}')
		at = to
	}
	return append(out, src[at:]...)
}
