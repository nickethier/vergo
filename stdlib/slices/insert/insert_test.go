package insert

import (
	"flag"
	"go/ast"
	"go/parser"
	"go/token"
	"os"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write insert.go")

// An edit replaces a part of Go's source. The comment in memory.go says why the
// result does the same.
type edit struct{ old, new string }

var insertEdits = []edit{
	{`func Insert[S ~[]E, E any](s S, i int, v ...E) S {`, `func insert(mem []uint64, s part, i int, v part) ([]uint64, part) {`},
	{`	_ = s[i:] // bounds check
`, `	_ = s.from(i) // bounds check
`},
	{`	m := len(v)
	if m == 0 {
		return s
`, `	m := v.len
	if m == 0 {
		return mem, s
`},
	{`	n := len(s)
`, `	n := s.len
`},
	{`		return append(s, v...)
`, `		return join(mem, s, v)
`},
	{`	if n+m > cap(s) {
`, `	if n+m > s.cap {
`},
	{`		s2 := append(s[:i], make(S, n+m-i)...)
		copy(s2[i:], v)
		copy(s2[i+m:], s[i:])
		return s2
`, `		mem, s2 := grow(mem, s.to(i), n+m-i)
		mem = move(mem, s2.from(i), v)
		mem = move(mem, s2.from(i+m), s.from(i))
		return mem, s2
`},
	{`	s = s[:n+m]
`, `	s = s.to(n + m)
`},
	{`	if !overlaps(v, s[i+m:]) {
`, `	if !overlaps(v, s.from(i+m)) {
`},
	{`		copy(s[i+m:], s[i:])
`, `		mem = move(mem, s.from(i+m), s.from(i))
`},
	{`		copy(s[i:], v)
`, `		mem = move(mem, s.from(i), v)
`},
	{`		// That's the result we want.
		return s
`, `		// That's the result we want.
		return mem, s
`},
	{`	copy(s[n:], v)
`, `	mem = move(mem, s.from(n), v)
`},
	{`	rotateRight(s[i:], m)
`, `	mem = rotateRight(mem, s.from(i), m)
`},
	{`	return s
}`, `	return mem, s
}`},
}

var overlapsEdits = []edit{
	{`func overlaps[E any](a, b []E) bool {
	if len(a) == 0 || len(b) == 0 {
`, `func overlaps(a, b part) bool {
	if a.len == 0 || b.len == 0 {
`},
	// Elements without a size are all equal, so it makes no difference how they move.
	{`	elemSize := unsafe.Sizeof(a[0])
	if elemSize == 0 {
		return false
	}
`, ``},
	{`	return uintptr(unsafe.Pointer(&a[0])) <= uintptr(unsafe.Pointer(&b[len(b)-1]))+(elemSize-1) &&
		uintptr(unsafe.Pointer(&b[0])) <= uintptr(unsafe.Pointer(&a[len(a)-1]))+(elemSize-1)
`, `	return a.at <= b.at+(b.len-1) &&
		b.at <= a.at+(a.len-1)
`},
}

var rotateLeftEdits = []edit{
	{`func rotateLeft[E any](s []E, r int) {
	Reverse(s[:r])
	Reverse(s[r:])
	Reverse(s)
}`, `func rotateLeft(mem []uint64, s part, r int) []uint64 {
	mem = reverse(mem, s.to(r))
	mem = reverse(mem, s.from(r))
	return reverse(mem, s)
}`},
}

var rotateRightEdits = []edit{
	{`func rotateRight[E any](s []E, r int) {
	rotateLeft(s, len(s)-r)
}`, `func rotateRight(mem []uint64, s part, r int) []uint64 {
	return rotateLeft(mem, s, s.len-r)
}`},
}

var reverseEdits = []edit{
	{`func Reverse[S ~[]E, E any](s S) {
	for i, j := 0, len(s)-1; i < j; i, j = i+1, j-1 {
		s[i], s[j] = s[j], s[i]
	}
}`, `func reverse(mem []uint64, s part) []uint64 {
	for i, j := 0, s.len-1; i < j; i, j = i+1, j-1 {
		mem = swap(mem, s.at+i, s.at+j)
	}
	return mem
}`},
}

func edited(t *testing.T, text string, edits []edit) string {
	t.Helper()
	for _, e := range edits {
		if n := strings.Count(text, e.old); n != 1 {
			t.Fatalf("Go's source has this %d times, not once:\n%s\nin\n%s", n, e.old, text)
		}
		text = strings.Replace(text, e.old, e.new, 1)
	}
	return text
}

// Vergo proves something about insert.go. This ties it to the source of the
// installed Go release.
func TestSource(t *testing.T) {
	src, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", "slices", "slices.go"))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "slices.go", src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	text := "// Made from Go's slices/slices.go by insert_test.go. Do not edit.\n\npackage insert\n"
	for _, f := range []struct {
		name  string
		edits []edit
	}{
		{"Insert", insertEdits}, {"overlaps", overlapsEdits}, {"rotateRight", rotateRightEdits},
		{"rotateLeft", rotateLeftEdits}, {"Reverse", reverseEdits},
	} {
		i := slices.IndexFunc(file.Decls, func(d ast.Decl) bool {
			d2, ok := d.(*ast.FuncDecl)
			return ok && d2.Recv == nil && d2.Name.Name == f.name
		})
		if i < 0 {
			t.Fatalf("package slices has no function %s", f.name)
		}
		d := file.Decls[i]
		text += "\n" + edited(t, string(src[fset.Position(d.Pos()).Offset:fset.Position(d.End()).Offset]), f.edits) + "\n"
	}
	if *update {
		if err := os.WriteFile("insert.go", []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile("insert.go")
	if err != nil {
		t.Fatal(err)
	}
	if string(got) != text {
		t.Errorf("insert.go is not what this Go release gives:\n%s", text)
	}
}

// call runs f and reports whether it panicked.
func call(f func()) (panicked bool) {
	defer func() { panicked = recover() != nil }()
	f()
	return false
}

// The copy returns what Go returns, and leaves the memory as Go does. This tries
// every place of s and v in one short array, and v in an array of its own.
func TestAgainstGo(t *testing.T) {
	const size = 9
	var array [2 * size]uint64 // s is in the first half, or in both
	for i := range array {
		array[i] = uint64(i + 100)
	}
	calls := 0
	for at := 0; at < size; at++ {
		for room := 0; at+room <= size; room++ {
			for n := 0; n <= room; n++ {
				for from := 0; from <= 2*size; from++ {
					for m := 0; m <= 4 && from+m <= len(array); m++ {
						for i := -1; i <= n+1; i++ {
							calls++
							memory := array
							var want, got, mem []uint64
							var s part
							panics := call(func() {
								want = slices.Insert(memory[at:at+n:at+room], i, memory[from:from+m]...)
							})
							if call(func() { mem, s = insert(array[:], part{at, n, room}, i, part{from, m, m}) }) != panics {
								t.Fatalf("insert at %d of memory[%d:%d:%d], %d elements from %d: only one of the two panics", i, at, at+n, at+room, m, from)
							}
							if panics {
								if i >= 0 && i <= n {
									t.Fatalf("panic for %d of %d", i, n)
								}
								continue
							}
							got = mem[s.at : s.at+s.len]
							if !slices.Equal(got, want) || !slices.Equal(mem[:len(array)], memory[:]) {
								t.Fatalf("insert at %d of memory[%d:%d:%d], %d elements from %d:\ngot  %v, memory %v\nwant %v, memory %v",
									i, at, at+n, at+room, m, from, got, mem, want, memory)
							}
							// Go returns memory of its own in the same cases.
							if inside := len(want) > 0 && &want[0] == &memory[min(at, len(memory)-1)]; len(want) > 0 && inside != (s.at == at) {
								t.Fatalf("insert at %d of memory[%d:%d:%d]: new memory %v, but Go %v", i, at, at+n, at+room, s.at != at, !inside)
							}
						}
					}
				}
			}
		}
	}
	if calls < 10000 {
		t.Errorf("only %d calls", calls)
	}
}
