package number

import (
	"bytes"
	"flag"
	std "fmt"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"math"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write number.go again from the installed Go release")

// declarations are the parts of fmt/format.go that number.go has, in this order.
var declarations = []string{"ldigits", "fmtFlags", "fmt", "writePadding", "pad", "fmtInteger"}

const header = `// Copyright 2009 The Go Authors. All rights reserved.
// Go's license is at https://go.dev/LICENSE.

// This file is made from fmt/format.go in Go's own library. Do not edit it.
// number_test.go makes it, and says why each change keeps what the code does.

// Package number is the part of package fmt that writes a whole number for %d,
// %4d, %04d and %-4d, in a form that Vergo can read. The differences are:
//
//   - The text is in a slice of the formatter, not behind a pointer.
//   - Room behind the end of a slice is not used. append makes room.
//   - Other verbs, a precision and the flag # are left out.
//   - The part of fmtInteger that writes the digits is a function of its own.
package number

import "unicode/utf8"

`

const footer = `
// Whole returns the text that a formatter with these settings has after it writes
// u behind the text old. A signed number has its bits in u.
func Whole(old []byte, u uint64, isSigned, zero, minus, widPresent bool, wid int) []byte {
	f := fmt{buf: old, fmtFlags: fmtFlags{widPresent: widPresent, minus: minus, zero: zero}, wid: wid}
	f.fmtInteger(u, isSigned)
	return f.buf
}
`

// An edit replaces a text that Go's source has exactly once.
type edit struct{ old, new string }

var edits = []edit{
	// Only the settings that the code below uses. Nothing else in package fmt reads
	// them while it writes a number.
	{"\tbuf *buffer\n", "\tbuf []byte\n"},
	{"\tprecPresent bool\n", ""},
	{"\tsharp       bool\n", ""},
	{`
	// For the formats %+v %#v, we set the plusV/sharpV flags
	// and clear the plus/sharp flags since %+v and %#v are in effect
	// different, flagless formats set at the top level.
	plusV  bool
	sharpV bool
`, ""},
	{"\twid  int // width\n\tprec int // precision\n", "\twid int // width\n"},
	{`
	// intbuf is large enough to store %b of an int64 with a sign and
	// avoids padding at the end of the struct on 32 bit architectures.
	intbuf [68]byte
`, ""},

	// Go adds n bytes to the text, in its own array if they fit and in a new one if
	// not. append does the same. Then every one of the n bytes is set to padByte.
	{`	buf := *f.buf
	oldLen := len(buf)
	newLen := oldLen + n
	// Make enough room for padding.
	if newLen > cap(buf) {
		buf = make(buffer, cap(buf)*2+n)
		copy(buf, *f.buf)
	}
`, ""},
	{"\tpadding := buf[oldLen:newLen]\n", "\tpadding := make([]byte, n)\n"},
	{"\t*f.buf = buf[:newLen]\n", "\tf.buf = append(f.buf, padding...)\n"},

	// buffer.write appends its argument.
	{"wid == 0 {\n\t\tf.buf.write(b)\n", "wid == 0 {\n\t\tf.buf = append(f.buf, b...)\n"},
	{"\t\tf.writePadding(width)\n\t\tf.buf.write(b)\n", "\t\tf.writePadding(width)\n\t\tf.buf = append(f.buf, b...)\n"},
	{"\t\tf.buf.write(b)\n\t\tf.writePadding(width)\n", "\t\tf.buf = append(f.buf, b...)\n\t\tf.writePadding(width)\n"},

	// The verbs d and v call fmtInteger with base 10, the digits ldigits, and a verb
	// that is not O.
	{"(u uint64, base int, isSigned bool, verb rune, digits string) {\n", "(u uint64, isSigned bool) {\n\tb := number(*f, u, isSigned)\n" + tail + "}\n\nfunc number(f fmt, u uint64, isSigned bool) []byte {\n"},
	{tail0, "\treturn buf[i:]\n"},

	// intbuf has 68 bytes. It can have bytes from an earlier number, but the code
	// only uses the bytes from i on, and it has just written these.
	{"\tbuf := f.intbuf[0:]\n", "\tsize := 68\n"},
	{"if f.widPresent || f.precPresent {", "if f.widPresent {"},
	{"width := 3 + f.wid + f.prec //", "width := 3 + f.wid //"},
	{"\t\tif width > len(buf) {\n", "\t\tif width > size {\n"},
	{"\t\t\tbuf = make([]byte, width)\n\t\t}\n\t}\n", "\t\t\tsize = width\n\t\t}\n\t}\n\tbuf := make([]byte, size)\n"},

	// Without a precision, only the second way is left.
	{`	if f.precPresent {
		prec = f.prec
		// Precision of 0 and value of 0 means "print nothing" but padding.
		if prec == 0 && u == 0 {
			oldZero := f.zero
			f.zero = false
			f.writePadding(f.wid)
			f.zero = oldZero
			return
		}
	} else if f.zero`, `	if f.zero`},

	// Only base 10.
	{"\tswitch base {\n\tcase 10:\n", ""},
	{"\t\t\tu = next\n\t\t}\n" + otherBases, "\t\t\tu = next\n\t\t}\n"},
	{"\tbuf[i] = digits[u]\n", "\tbuf[i] = ldigits[u]\n"},

	// Only without the flag # and the verb O.
	{prefixes, ""},
}

// tail0 is the end of fmtInteger.
const tail0 = `
	// Left padding with zeros has already been handled like precision earlier
	// or the f.zero flag is ignored due to an explicitly set precision.
	oldZero := f.zero
	f.zero = false
	f.pad(buf[i:])
	f.zero = oldZero
`

var tail = strings.Replace(tail0, "buf[i:]", "b", 1)

const otherBases = `	case 16:
		for u >= 16 {
			i--
			buf[i] = digits[u&0xF]
			u >>= 4
		}
	case 8:
		for u >= 8 {
			i--
			buf[i] = byte('0' + u&7)
			u >>= 3
		}
	case 2:
		for u >= 2 {
			i--
			buf[i] = byte('0' + u&1)
			u >>= 1
		}
	default:
		panic("fmt: unknown base; can't happen")
	}
`

const prefixes = `	// Various prefixes: 0x, -, etc.
	if f.sharp {
		switch base {
		case 2:
			// Add a leading 0b.
			i--
			buf[i] = 'b'
			i--
			buf[i] = '0'
		case 8:
			if buf[i] != '0' {
				i--
				buf[i] = '0'
			}
		case 16:
			// Add a leading 0x or 0X.
			i--
			buf[i] = digits[16]
			i--
			buf[i] = '0'
		}
	}
	if verb == 'O' {
		i--
		buf[i] = 'o'
		i--
		buf[i] = '0'
	}

`

func made(t *testing.T) []byte {
	root, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	src, err := os.ReadFile(filepath.Join(strings.TrimSpace(string(root)), "src", "fmt", "format.go"))
	if err != nil {
		t.Fatal(err)
	}
	fset := token.NewFileSet()
	file, err := parser.ParseFile(fset, "format.go", src, parser.SkipObjectResolution)
	if err != nil {
		t.Fatal(err)
	}
	found := map[string]string{}
	for _, d := range file.Decls {
		var name string
		switch d := d.(type) {
		case *ast.FuncDecl:
			name = d.Name.Name
		case *ast.GenDecl:
			switch s := d.Specs[0].(type) {
			case *ast.TypeSpec:
				name = s.Name.Name
			case *ast.ValueSpec:
				name = s.Names[0].Name
			}
		}
		found[name] = string(src[fset.Position(d.Pos()).Offset:fset.Position(d.End()).Offset])
	}
	var text strings.Builder
	for _, name := range declarations {
		if found[name] == "" {
			t.Fatalf("Go's source does not have %s", name)
		}
		text.WriteString(found[name] + "\n\n")
	}
	source := text.String()
	out := source
	for _, e := range edits {
		if n := strings.Count(source, e.old); n != 1 {
			t.Fatalf("Go's source has this text %d times:\n%s", n, e.old)
		}
		if n := strings.Count(out, e.old); n != 1 {
			t.Fatalf("after the edits before it, the source has this text %d times:\n%s", n, e.old)
		}
		out = strings.Replace(out, e.old, e.new, 1)
	}
	code, err := format.Source([]byte(header + out + footer))
	if err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
	return code
}

// number.go is exactly the edited source of the installed Go release.
func TestSource(t *testing.T) {
	want := made(t)
	if *update {
		if err := os.WriteFile("number.go", want, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile("number.go")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, want) {
		t.Error("number.go is not the edited source of the installed Go release. If Go's source changed, check that every edit still keeps what the code does. Then run go test ./fmt/number -run TestSource -update")
	}
}

// Whole writes what fmt.Sprintf writes.
func TestSame(t *testing.T) {
	numbers := []int64{0, 1, -1, 5, -9, 10, -10, math.MaxInt64, math.MinInt64, math.MinInt64 + 1}
	for n := int64(1); n < math.MaxInt64/10; n *= 10 {
		numbers = append(numbers, n*7-1, n*7, -n*7, n*10-1, -n*10)
	}
	for _, n := range numbers {
		for _, width := range []int{-1, 0, 1, 2, 3, 4, 7, 19, 20, 21, 22, 64, 65, 66, 100, 1000, 1000000} {
			if width == 1000000 && n > 1 {
				continue
			}
			for _, flags := range []string{"", "0", "-", "-0"} {
				verb := "%" + flags
				if width > 0 {
					verb += std.Sprint(width)
				} else if width == 0 && flags != "" {
					continue // %00d has no width
				}
				zero, minus := strings.Contains(flags, "0"), strings.Contains(flags, "-")
				for _, old := range []string{"", "é 1"} {
					if got, want := string(Whole([]byte(old), uint64(n), true, zero, minus, width >= 0, max(width, 0))), std.Sprintf(old+verb+"d", n); got != want {
						t.Fatalf("%sd of %d: %q, and fmt gives %q", verb, n, got, want)
					}
					if got, want := string(Whole([]byte(old), uint64(n), false, zero, minus, width >= 0, max(width, 0))), std.Sprintf(old+verb+"v", uint64(n)); got != want {
						t.Fatalf("%sv of %d: %q, and fmt gives %q", verb, uint64(n), got, want)
					}
				}
			}
		}
	}
}
