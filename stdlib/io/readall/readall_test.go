package readall

import (
	"bytes"
	"flag"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"io"
	"math"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
	"unsafe"
)

var update = flag.Bool("update", false, "write bytes.go, strings.go and limited.go")

// An edit replaces a part of Go's source. The comment in readall.go says why the
// result does the same.
type edit struct{ old, new string }

// NAME is bytes or strings, and Name is Bytes or Strings. READER is the type of the
// reader that ReadAll gets: NAMEReader, or limitedName for an io.LimitedReader.
var structEdits = []edit{{`type Reader struct {`, `type NAMEReader struct {`}}

var readEdits = []edit{
	{`func (r *Reader) Read(b []byte) (n int, err error) {`, `func (r *NAMEReader) Read(room int) (b []byte, err error) {`},
	{`		return 0, io.EOF
`, `		return nil, io.EOF
`},
	{`	n = copy(b, r.s[r.i:])
	r.i += int64(n)
`, `	b = []byte(r.s[r.i:])
	if len(b) > room {
		b = b[:room]
	}
	r.i += int64(len(b))
`},
}

var readAllEdits = []edit{
	{`func ReadAll(r Reader) ([]byte, error) {`, `func readAllName(r *READER, caps []int) ([]byte, error) {`},
	{`	b := make([]byte, 0, 512)
`, `	b := make([]byte, 0, 512)
	capacity := 512
`},
	{`	chunks := make([][]byte, 0, 4)
`, `	chunks := make([]string, 0, 4)
`},
	{`		n, err := r.Read(b[len(b):cap(b)])
		b = b[:len(b)+n]
`, `		read, err := r.Read(capacity - len(b))
		b = append(b, read...)
`},
	{`			if err == EOF {
`, `			if err == io.EOF {
`},
	{`		if cap(b)-len(b) < cap(b)/16 {
`, `		if capacity-len(b) < capacity/16 {
`},
	{`			chunks = append(chunks, b)
`, `			chunks = append(chunks, string(b))
`},
	{`			b = append([]byte(nil), make([]byte, next)...)[:0]
`, `			b = append([]byte(nil), make([]byte, next)...)[:0]
			capacity = next
			if block := len(chunks) - 1; block < len(caps) && caps[block] > next {
				capacity = caps[block]
			}
`},
}

var limitedEdits = []edit{
	{`type LimitedReader struct {`, `type limitedName struct {`},
	{`	R Reader //`, `	R *NAMEReader //`},
}

var limitedReadEdits = []edit{
	{`func (l *LimitedReader) Read(p []byte) (n int, err error) {`, `func (l *limitedName) Read(room int) (b []byte, err error) {`},
	{`		return 0, EOF
`, `		return nil, io.EOF
`},
	{`	if int64(len(p)) > l.N {
		p = p[0:l.N]
`, `	if int64(room) > l.N {
		room = int(l.N)
`},
	{`	n, err = l.R.Read(p)
	l.N -= int64(n)
`, `	b, err = l.R.Read(room)
	l.N -= int64(len(b))
`},
}

// declaration returns the source of a type, function or method of a Go file,
// without the comment above it. A method is Read, or Type.Read if the file has
// several.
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
		found := ""
		switch d := d.(type) {
		case *ast.FuncDecl:
			found = d.Name.Name
			if receiver, method, ok := strings.Cut(name, "."); ok && d.Recv != nil && found == method {
				if star, ok := d.Recv.List[0].Type.(*ast.StarExpr); ok && star.X.(*ast.Ident).Name == receiver {
					found = name
				}
			}
		case *ast.GenDecl:
			if s, ok := d.Specs[0].(*ast.TypeSpec); ok {
				found = s.Name.Name
			}
		}
		if found == name {
			return string(src[fset.Position(d.Pos()).Offset:fset.Position(d.End()).Offset])
		}
	}
	t.Fatalf("%s has no %s", file, name)
	return ""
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

// Vergo proves something about bytes.go, strings.go and limited.go. This ties them
// to the source of the installed Go release.
func TestSource(t *testing.T) {
	const start = " by readall_test.go. Do not edit.\n\npackage readall\n\nimport \"io\"\n"
	texts := map[string]string{"limited.go": "// Made from Go's io/io.go" + start}
	for _, names := range [][2]string{{"bytes", "Bytes"}, {"strings", "Strings"}} {
		fill := func(reader, all, text string) string {
			return strings.NewReplacer("READER", reader, "readAllName", "readAll"+all, "NAME", names[0], "limitedName", "limited"+names[1]).Replace(text)
		}
		all := edited(t, declaration(t, "io/io.go", "ReadAll"), readAllEdits) + "\n"
		file := names[0] + "/reader.go"
		texts[names[0]+".go"] = "// Made from Go's " + file + " and io/io.go" + start + "\n" + fill(names[0]+"Reader", names[1],
			edited(t, declaration(t, file, "Reader"), structEdits)+"\n\n"+
				edited(t, declaration(t, file, "Read"), readEdits)+"\n\n"+all)
		texts["limited.go"] += "\n" + fill("limited"+names[1], "Limited"+names[1],
			edited(t, declaration(t, "io/io.go", "LimitedReader"), limitedEdits)+"\n\n"+
				edited(t, declaration(t, "io/io.go", "LimitedReader.Read"), limitedReadEdits)+"\n\n"+all)
	}
	for name, text := range texts {
		// The names of types have other lengths, so gofmt puts comments elsewhere.
		formatted, err := format.Source([]byte(text))
		if err != nil {
			t.Fatal(err)
		}
		if *update {
			if err := os.WriteFile(name, formatted, 0o644); err != nil {
				t.Fatal(err)
			}
		}
		got, err := os.ReadFile(name)
		if err != nil {
			t.Fatal(err)
		}
		if !bytes.Equal(got, formatted) {
			t.Errorf("%s is not what this Go release gives:\n%s", name, formatted)
		}
	}
}

// The loop is the same for all readers, so both proofs have the same text about it.
func TestSharedProof(t *testing.T) {
	shared := func(file string) string {
		text, err := os.ReadFile(file)
		if err != nil {
			t.Fatal(err)
		}
		part, _, ok := strings.Cut(string(text), "\n-- The reader\n")
		if !ok {
			t.Fatalf("%s does not say where the part about its reader starts", file)
		}
		return part
	}
	if shared("Proof.lean") != shared("LimitedProof.lean") {
		t.Error("Proof.lean and LimitedProof.lean differ before the line \"The reader\"")
	}
}

// fields gives access to the fields of bytes.Reader and strings.Reader. TestSource
// checks that they have these three.
type fields[S []byte | string] struct {
	s        S
	i        int64
	prevRune int
}

// blocks passes the calls of Read on, and writes down the capacities that Go
// chooses for the blocks after the first one, as caps gives them.
type blocks struct {
	io.Reader
	capacity, used int
	caps           []int
}

func (r *blocks) Read(b []byte) (int, error) {
	if r.capacity == 0 {
		r.capacity = len(b)
	} else if r.capacity-r.used < r.capacity/16 {
		r.capacity, r.used = len(b), 0
		r.caps = append(r.caps, len(b))
	}
	n, err := r.Reader.Read(b)
	r.used += n
	return n, err
}

func realCaps(t *testing.T, r io.Reader) []int {
	t.Helper()
	spy := &blocks{Reader: r}
	if _, err := io.ReadAll(spy); err != nil {
		t.Fatal(err)
	}
	return spy.caps
}

// The functions here return what Go's io.ReadAll returns, and leave the reader in
// the same state.
func TestAgainstGo(t *testing.T) {
	// The first ends of blocks if Go made them no larger than ReadAll asks, and
	// if it makes them as this release does.
	sizes := []int{0, 1, 2, 100, 1 << 16, 1 << 20}
	total, next := 512, 256
	for range 12 {
		sizes = append(sizes, total-total/16, total)
		total, next = total+next, next+next/2
	}
	total = 512
	for _, c := range realCaps(t, bytes.NewReader(make([]byte, 1<<20))) {
		sizes = append(sizes, total)
		total += c
	}

	for _, size := range sizes {
		for around := -2; around <= 2; around++ {
			n := size + around
			if n < 0 {
				continue
			}
			s := make([]byte, n)
			for i := range s {
				s[i] = byte(i*31 + i>>8)
			}
			for _, i := range []int64{0, 1, 3, int64(n) - 1, int64(n), int64(n) + 1, 1 << 40} {
				if i < 0 {
					continue
				}
				br, sr := bytes.NewReader(s), strings.NewReader(string(s))
				br.Seek(i, io.SeekStart)
				sr.Seek(i, io.SeekStart)
				bf, sf := (*fields[[]byte])(unsafe.Pointer(br)), (*fields[string])(unsafe.Pointer(sr))
				bf.prevRune, sf.prevRune = 7, 7
				again := bytes.NewReader(s)
				again.Seek(i, io.SeekStart)
				real := realCaps(t, again)
				want, wantErr := io.ReadAll(br)
				wantString, wantStringErr := io.ReadAll(sr)
				for _, caps := range [][]int{nil, real, {0, -1, 4096, 1}, {257, 100000}} {
					got, end, prev, err := Bytes(s, i, 7, caps)
					if !bytes.Equal(got, want) || got == nil || want == nil || err != wantErr || end != bf.i || prev != bf.prevRune {
						t.Fatalf("Bytes: %d bytes from %d, caps %v: got %d bytes, %v, %d, %d; Go returns %d bytes, %v, %d, %d",
							n, i, caps, len(got), err, end, prev, len(want), wantErr, bf.i, bf.prevRune)
					}
					got, end, prev, err = String(string(s), i, 7, caps)
					if !bytes.Equal(got, wantString) || got == nil || wantString == nil || err != wantStringErr || end != sf.i || prev != sf.prevRune {
						t.Fatalf("String: %d bytes from %d, caps %v: got %d bytes, %v, %d, %d; Go returns %d bytes, %v, %d, %d",
							n, i, caps, len(got), err, end, prev, len(wantString), wantStringErr, sf.i, sf.prevRune)
					}
				}
			}
		}
	}
}

// The same for a reader with a limit, around the ends of blocks, the end of the
// bytes and the ends of the range of an int64.
func TestLimitedAgainstGo(t *testing.T) {
	for _, size := range []int{0, 1, 511, 512, 513, 768, 5000, 1 << 16} {
		s := make([]byte, size)
		for i := range s {
			s[i] = byte(i*31 + i>>8)
		}
		limits := []int64{math.MinInt64, -1, 0, 1, 2, 480, 481, 511, 512, 513, 751, 752, 753, 767, 768, 769, 1 << 14, math.MaxInt32, math.MaxInt32 + 1, 1 << 32, 1<<32 + 1, math.MaxInt64}
		for _, i := range []int64{0, 1, 3, int64(size) - 1, int64(size), int64(size) + 1, 1 << 40} {
			if i < 0 {
				continue
			}
			for _, n := range append(limits, int64(size)-i-1, int64(size)-i, int64(size)-i+1) {
				br, sr := bytes.NewReader(s), strings.NewReader(string(s))
				br.Seek(i, io.SeekStart)
				sr.Seek(i, io.SeekStart)
				bf, sf := (*fields[[]byte])(unsafe.Pointer(br)), (*fields[string])(unsafe.Pointer(sr))
				bf.prevRune, sf.prevRune = 7, 7
				bl, sl := io.LimitReader(br, n).(*io.LimitedReader), io.LimitReader(sr, n).(*io.LimitedReader)
				want, wantErr := io.ReadAll(bl)
				wantString, wantStringErr := io.ReadAll(sl)
				for _, caps := range [][]int{nil, {0, -1, 4096, 1}, {257, 100000}} {
					got, end, prev, left, err := LimitedBytes(s, i, 7, n, caps)
					if !bytes.Equal(got, want) || got == nil || want == nil || err != wantErr || end != bf.i || prev != bf.prevRune || left != bl.N {
						t.Fatalf("LimitedBytes: %d bytes from %d, limit %d, caps %v: got %d bytes, %v, %d, %d, %d; Go returns %d bytes, %v, %d, %d, %d",
							size, i, n, caps, len(got), err, end, prev, left, len(want), wantErr, bf.i, bf.prevRune, bl.N)
					}
					got, end, prev, left, err = LimitedString(string(s), i, 7, n, caps)
					if !bytes.Equal(got, wantString) || got == nil || wantString == nil || err != wantStringErr || end != sf.i || prev != sf.prevRune || left != sl.N {
						t.Fatalf("LimitedString: %d bytes from %d, limit %d, caps %v: got %d bytes, %v, %d, %d, %d; Go returns %d bytes, %v, %d, %d, %d",
							size, i, n, caps, len(got), err, end, prev, left, len(wantString), wantStringErr, sf.i, sf.prevRune, sl.N)
					}
				}
			}
		}
	}
}

// No method of the two readers makes i negative. With such an i, both panic.
func TestNegativePosition(t *testing.T) {
	br, sr := bytes.NewReader([]byte("abc")), strings.NewReader("abc")
	(*fields[[]byte])(unsafe.Pointer(br)).i = -1
	(*fields[string])(unsafe.Pointer(sr)).i = -1
	for name, call := range map[string]func(){
		"bytes.Reader":   func() { io.ReadAll(br) },
		"strings.Reader": func() { io.ReadAll(sr) },
		"with a limit":   func() { io.ReadAll(io.LimitReader(br, 1)) },
		"Bytes":          func() { Bytes([]byte("abc"), -1, 0, nil) },
		"String":         func() { String("abc", -1, 0, nil) },
		"LimitedBytes":   func() { LimitedBytes([]byte("abc"), -1, 0, 1, nil) },
		"LimitedString":  func() { LimitedString("abc", -1, 0, 1, nil) },
	} {
		func() {
			defer func() {
				if recover() == nil {
					t.Errorf("%s does not panic", name)
				}
			}()
			call()
		}()
	}
}
