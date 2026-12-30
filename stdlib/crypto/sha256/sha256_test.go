package sha256

import (
	"bytes"
	std "crypto/sha256"
	"encoding/hex"
	"flag"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"math/rand/v2"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write digest.go")

const source = "crypto/internal/fips140/sha256/"

// Each part is a declaration of Go's source, found by one of the names in it.
var parts = []struct {
	file, name string
	edits      []edit
}{
	{"sha256.go", "size", nil},
	{"sha256.go", "size224", nil},
	{"sha256.go", "blockSize", nil},
	{"sha256.go", "maxAsmIters", nil},
	{"sha256.go", "maxAsmSize", nil},
	{"sha256.go", "chunk", nil},
	{"sha256.go", "Digest", []edit{{
		"	x     [chunk]byte\n",
		"	x     string\n",
		// Only the first nx bytes of the array x matter: Write and checkSum read no
		// others, and Write sets every byte before it counts it in nx. Here x is a
		// text with just these bytes. After a full block, nx is 0 and the bytes stay
		// behind, as in Go. A text never changes, so a copy of a Digest has its own,
		// as it has with an array.
	}}},
	{"sha256.go", "Reset", nil},
	{"sha256.go", "New", nil},
	{"sha256.go", "Write", []edit{
		{
			"		n := copy(d.x[d.nx:], p)\n",
			"		n := min(chunk-d.nx, len(p))\n		d.x = d.x[:d.nx] + string(p[:n])\n",
			// This is how many bytes copy moves, and where it puts them.
		},
		{
			"			block(d, d.x[:])\n",
			"			blockGeneric(d, []byte(d.x))\n",
			// Here nx is chunk, so x has all bytes of the array. Without assembly, the
			// function block only calls blockGeneric.
		},
		{"			block(d, p[:maxAsmSize])\n", "			blockGeneric(d, p[:maxAsmSize])\n"},
		{"		block(d, p[:n])\n", "		blockGeneric(d, p[:n])\n"},
		{
			"		d.nx = copy(d.x[:], p)\n",
			"		d.nx = min(chunk, len(p))\n		d.x = string(p[:d.nx])\n",
			// As above.
		},
	}},
	{"sha256.go", "Sum", []edit{{
		"	fips140.RecordApproved()\n",
		"",
		// This notes in the goroutine that it used an approved algorithm. It does
		// nothing to the hash.
	}}},
	{"sha256.go", "checkSum", []edit{
		{
			"checkSum() [size]byte {\n",
			"checkSum() []byte {\n",
			// The caller only appends the bytes of the array to a slice.
		},
		{
			"	var tmp [64 + 8]byte // padding + length buffer\n",
			"	tmp := make([]byte, 64+8) // padding + length buffer\n",
			// Nothing copies or compares the array.
		},
		{
			"	padlen := tmp[:t+8]\n	byteorder.BEPutUint64(padlen[t+0:], len)\n",
			"	padlen := binary.BigEndian.AppendUint64(tmp[:t], len)\n",
			// Both give the first t bytes of tmp and the eight bytes of len. tmp is not
			// used after this. If there is no room for the eight bytes, Go panics at
			// tmp[:t+8]. But t is at most 64, because it is 56-len%64 or 120-len%64, and
			// the latter only if len%64 is at least 56.
		},
		{
			"	var digest [size]byte\n",
			"	digest := make([]byte, 0, size)\n",
			// The eight numbers fill the array from its first byte to its last one. For
			// SHA-224, seven numbers fill the 28 bytes that Sum takes.
		},
		put("0", "0"), put("4", "1"), put("8", "2"), put("12", "3"),
		put("16", "4"), put("20", "5"), put("24", "6"), put("28", "7"),
	}},
	{"sha256block.go", "_K", nil},
	{"sha256block.go", "blockGeneric", nil},
}

// An edit replaces a part of Go's source.
type edit struct{ old, new string }

func put(at, i string) edit {
	return edit{
		"byteorder.BEPutUint32(digest[" + at + ":], d.h[" + i + "])\n",
		"digest = binary.BigEndian.AppendUint32(digest, d.h[" + i + "])\n",
	}
}

// declaration returns the source of the declaration of name, without the comment
// above it.
func declaration(t *testing.T, file, name string) string {
	t.Helper()
	src, err := os.ReadFile(filepath.Join(runtime.GOROOT(), "src", filepath.FromSlash(source+file)))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	f, err := parser.ParseFile(fset, file, src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	for _, d := range f.Decls {
		found := false
		switch d := d.(type) {
		case *ast.FuncDecl:
			found = d.Name.Name == name
		case *ast.GenDecl:
			for _, s := range d.Specs {
				switch s := s.(type) {
				case *ast.TypeSpec:
					found = found || s.Name.Name == name
				case *ast.ValueSpec:
					for _, id := range s.Names {
						found = found || id.Name == name
					}
				}
			}
		}
		if found {
			return string(src[fset.Position(d.Pos()).Offset:fset.Position(d.End()).Offset])
		}
	}
	t.Fatalf("%s has no %s", file, name)
	return ""
}

// Vergo proves something about digest.go. This ties it to the source of the
// installed Go release.
func TestSource(t *testing.T) {
	text := "// Made from Go's " + source + " by sha256_test.go. Do not edit.\n\npackage sha256\n\nimport (\n\t\"encoding/binary\"\n\t\"math/bits\"\n)\n"
	for _, p := range parts {
		s := declaration(t, p.file, p.name)
		for _, e := range p.edits {
			if n := strings.Count(s, e.old); n != 1 {
				t.Fatalf("Go's source has this %d times, not once:\n%s\nin\n%s", n, e.old, s)
			}
			s = strings.Replace(s, e.old, e.new, 1)
		}
		text += "\n" + s + "\n"
	}
	want, err := format.Source([]byte(text))
	if err != nil {
		t.Fatal(err)
	}
	if *update {
		if err := os.WriteFile("digest.go", want, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile("digest.go")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, want) {
		t.Errorf("digest.go is not what this Go release gives:\n%s", want)
	}
}

// The edit of the calls of block needs this: without assembly, it only calls
// blockGeneric.
func TestBlockSource(t *testing.T) {
	want := "func block(dig *Digest, p []byte) {\n\tblockGeneric(dig, p)\n}"
	if got := declaration(t, "sha256block_noasm.go", "block"); got != want {
		t.Errorf("block is now\n%s", got)
	}
}

// The checksums are those of Go's crypto/sha256, for messages in pieces of many
// sizes. On most processors, that package runs assembly.
func TestAgainstGo(t *testing.T) {
	check := func(pieces []string) {
		t.Helper()
		h := std.New()
		var all []byte
		for i, got := range Sums(pieces) {
			h.Write([]byte(pieces[i]))
			all = append(all, pieces[i]...)
			one := std.Sum256(all)
			if got != string(h.Sum(nil)) || got != string(one[:]) {
				t.Fatalf("after piece %d, with %d bytes: %x, but Go has %x", i, len(all), got, one)
			}
		}
	}
	r := rand.New(rand.NewPCG(1, 2))
	text := func(n int) string {
		b := make([]byte, n)
		for i := range b {
			b[i] = byte(r.Uint32())
		}
		return string(b)
	}
	for n := range 200 {
		check([]string{text(n)})
		check([]string{text(n), text(n), "", text(1)})
	}
	for first := range 65 {
		for second := range 130 {
			check([]string{text(first), text(second)})
		}
	}
	for _, n := range []int{maxAsmSize - 1, maxAsmSize, maxAsmSize + 1, maxAsmSize + 63, maxAsmSize + 64, 2 * maxAsmSize, 2*maxAsmSize + 65, 300_000} {
		check([]string{text(n), text(5)})
		check([]string{text(5), text(n), text(n)})
	}
	for range 200 {
		var pieces []string
		for range r.IntN(20) {
			pieces = append(pieces, text(r.IntN(1<<r.IntN(12))))
		}
		check(pieces)
	}
}

// Two examples that NIST publishes for SHA-256.
func TestExamples(t *testing.T) {
	for text, want := range map[string]string{
		"abc": "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad",
		"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq": "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1",
	} {
		if got := hex.EncodeToString([]byte(Sums([]string{text})[0])); got != want {
			t.Errorf("%q: %s, want %s", text, got, want)
		}
	}
}
