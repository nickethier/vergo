package compare

import (
	"bytes"
	"flag"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write compare.go")

// declaration returns the source of a function of a Go file, without the comment
// above it.
func declaration(t *testing.T, file, name string) string {
	t.Helper()
	src, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", filepath.FromSlash(file)))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, file, src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range f.Decls {
		if d, ok := d.(*ast.FuncDecl); ok && d.Name.Name == name {
			return string(src[fset.Position(d.Pos()).Offset:fset.Position(d.End()).Offset])
		}
	}
	t.Fatalf("%s has no %s", file, name)
	return ""
}

// Vergo proves something about compare.go. This ties it to the source of the
// installed Go release. The one edit drops the name of a package, because the
// three functions are in one package here.
func TestSource(t *testing.T) {
	const old = "bytealg.CompareString("
	compare := declaration(t, "strings/compare.go", "Compare")
	if strings.Count(compare, old) != 1 {
		t.Fatalf("strings.Compare does something else in this Go release:\n%s", compare)
	}
	const file = "internal/bytealg/compare_generic.go"
	text := "// Copyright 2018 The Go Authors. All rights reserved.\n// Go's license is at https://go.dev/LICENSE.\n\n" +
		"// Made from Go's strings/compare.go and " + file + " by compare_test.go. Do not edit.\n\n" +
		"// Package compare is the plain Go version of strings.Compare.\npackage compare\n\n" +
		strings.Replace(compare, old, "CompareString(", 1) + "\n\n" +
		declaration(t, file, "CompareString") + "\n\n" +
		declaration(t, file, "runtime_cmpstring") + "\n"
	if *update {
		if err := os.WriteFile("compare.go", []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile("compare.go")
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != text {
		t.Errorf("compare.go is not what this Go release gives:\n%s", text)
	}
}

// strings.Compare runs assembly on this processor. It returns the same as the
// plain Go version, for texts that are equal up to each position and length
// around the sizes of the blocks that the assembly compares at once.
func TestAgainstAssembly(t *testing.T) {
	same := bytes.Repeat([]byte{0, 1, 'a', 0x7f, 0x80, 0xff, 'z'}, 40)
	check := func(a, b string) {
		t.Helper()
		if got, want := Compare(a, b), strings.Compare(a, b); got != want {
			t.Fatalf("Compare(%q, %q) = %d, and strings.Compare returns %d", a, b, got, want)
		}
	}
	for n := range 140 {
		for shift := range 9 {
			a := string(same[shift : shift+n])
			// b has the same bytes in other memory.
			for more := range 3 {
				b := string(append([]byte(nil), same[shift:shift+n+more]...))
				check(a, b)
				check(b, a)
			}
			for i := range n {
				for _, x := range []byte{0, 0x7f, 0x80, 0xff} {
					b := []byte(a)
					b[i] = x
					check(a, string(b))
					check(string(b), a)
				}
			}
		}
	}
}
