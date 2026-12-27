package parse

import (
	"bytes"
	"flag"
	"go/ast"
	"go/format"
	"go/parser"
	"go/token"
	"go/types"
	"net/netip"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

var update = flag.Bool("update", false, "write parse.go again from the installed Go release")

// declarations are the parts of netip.go that parse.go has, in this order and
// without the comments in front of them.
var declarations = []string{
	"uint128", "Addr", "addrDetail", "z0", "IPv6Unspecified", "AddrFrom4", "AddrFrom16",
	"ParseAddr", "parseAddrError", "parseAddrError.Error", "parseIPv4Fields", "parseIPv4", "parseIPv6",
	"Addr.Is4", "Addr.Is6", "Addr.WithZone",
}

const header = `// Copyright 2020 The Go Authors. All rights reserved.
// Go's license is at https://go.dev/LICENSE.

// This file is made from net/netip/netip.go in Go's own library. Do not edit it.
// source_test.go makes it, and says why each change keeps what the code does.

// Package parse is netip.ParseAddr in a form that Vergo can read. It does
// the same, and panics in the same cases. The differences are:
//
//   - Bytes are in slices of 4 and 16 bytes, not in arrays, and parseIPv4Fields
//     returns its four bytes. In Go's source, it writes them for its caller.
//   - parseIPv6 is in three functions, and has a loop for clear.
//   - encoding/binary and strings stand for two internal packages.
//   - unique.Make is not here. A handle holds the details of the address itself.
//     So a proof about this package says nothing about unique.Make.
package parse

import (
	"encoding/binary"
	"math"
	"strconv"
	"strings"
)

// handle stands for unique.Handle[addrDetail]. Two handles from unique.Make are
// equal exactly if their details are, and none is equal to the zero handle. The
// same is true here.
type handle struct {
	made   bool
	detail addrDetail
}

`

// An edit replaces a text that Go's source has exactly once.
type edit struct{ old, new string }

// digits is the loop in parseIPv6 that reads one group of hex digits.
const digits = `
		off := 0
		acc := uint32(0)
		for ; off < len(s); off++ {
			c := s[off]
			if c >= '0' && c <= '9' {
				acc = (acc << 4) + uint32(c-'0')
			} else if c >= 'a' && c <= 'f' {
				acc = (acc << 4) + uint32(c-'a'+10)
			} else if c >= 'A' && c <= 'F' {
				acc = (acc << 4) + uint32(c-'A'+10)
			} else {
				break
			}
			if off > 3 {
				//more than 4 digits in group, fail.
				return Addr{}, parseAddrError{in: in, msg: "each group must have 4 or less digits", at: s}
			}
			if acc > math.MaxUint16 {
				// Overflow, fail.
				return Addr{}, parseAddrError{in: in, msg: "IPv6 field has value >=2^16", at: s}
			}
		}
		if off == 0 {
			// No digits found, fail.
			return Addr{}, parseAddrError{in: in, msg: "each colon-separated field must have at least one digit", at: s}
		}
`

var edits = []edit{
	// unique.Make. See the type handle.
	{"\tz unique.Handle[addrDetail]\n", "\tz handle\n"},
	{"\tz0    unique.Handle[addrDetail]\n", "\tz0    handle\n"},
	{"unique.Make(addrDetail{})", "handle{made: true}"},
	{"unique.Make(addrDetail{isV6: true})", "handle{made: true, detail: addrDetail{isV6: true}}"},
	{"unique.Make(addrDetail{isV6: true, zoneV6: zone})", "handle{made: true, detail: addrDetail{isV6: true, zoneV6: zone}}"},

	// Only Go's own library can import internal packages. BigEndian.Uint64 has the
	// same body as BEUint64, and strings.IndexByte only calls IndexByteString.
	{"byteorder.BEUint64(addr[:8])", "binary.BigEndian.Uint64(addr[:8])"},
	{"byteorder.BEUint64(addr[8:])", "binary.BigEndian.Uint64(addr[8:])"},
	{"bytealg.IndexByteString(s, '%')", "strings.IndexByte(s, '%')"},

	// These functions only read the bytes, and every caller here has a slice with
	// as many of them as the array.
	{"func AddrFrom4(addr [4]byte) Addr", "func AddrFrom4(addr []byte) Addr"},
	{"func AddrFrom16(addr [16]byte) Addr", "func AddrFrom16(addr []byte) Addr"},

	// parseIPv4Fields writes to four bytes of its caller. Here it makes four bytes
	// and returns them, so fields[pos] panics for the same pos. Its callers do not
	// use the bytes after an error. Without an error, it has written all four.
	{"off, end int, fields []uint8) error {\n", "off, end int) ([]uint8, error) {\n\tfields := make([]uint8, 4)\n"},
	{`return parseAddrError{in: in, msg: "IPv4 field has octet`, `return nil, parseAddrError{in: in, msg: "IPv4 field has octet`},
	{`return parseAddrError{in: in, msg: "IPv4 field has value`, `return nil, parseAddrError{in: in, msg: "IPv4 field has value`},
	{`return parseAddrError{in: in, msg: "IPv4 field must have`, `return nil, parseAddrError{in: in, msg: "IPv4 field must have`},
	{`return parseAddrError{in: in, msg: "IPv4 address too long`, `return nil, parseAddrError{in: in, msg: "IPv4 address too long`},
	{`return parseAddrError{in: in, msg: "unexpected character", at: s[i:]`, `return nil, parseAddrError{in: in, msg: "unexpected character", at: s[i:]`},
	{`return parseAddrError{in: in, msg: "IPv4 address too short`, `return nil, parseAddrError{in: in, msg: "IPv4 address too short`},
	{"\tfields[3] = uint8(val)\n\treturn nil\n", "\tfields[3] = uint8(val)\n\treturn fields, nil\n"},
	{"\tvar fields [4]uint8\n\terr = parseIPv4Fields(s, 0, len(s), fields[:])\n", "\tfields, err := parseIPv4Fields(s, 0, len(s))\n"},

	// The slice ip[i:i+4] of 16 bytes panics exactly if i or i+3 is not an index.
	// The first new line panics then too, and also before the call.
	{"\t\t\terr := parseIPv4Fields(in, end-len(s), end, ip[i:i+4])\n", "\t\t\t_, _ = ip[i], ip[i+3]\n\t\t\tfields, err := parseIPv4Fields(in, end-len(s), end)\n"},
	{"\t\t\ts = \"\"\n\t\t\ti += 4\n", "\t\t\tfor j := range 4 {\n\t\t\t\tip[i+j] = fields[j]\n\t\t\t}\n\t\t\ts = \"\"\n\t\t\ti += 4\n"},
	{"\tvar ip [16]byte\n", "\tip := make([]byte, 16)\n"},

	// n is at least 1 here, because i < 16. So the slice in clear panics exactly if
	// the first or the last index of the loop is outside of ip.
	{"\t\tclear(ip[ellipsis : ellipsis+n])\n", "\t\tfor j := ellipsis; j < ellipsis+n; j++ {\n\t\t\tip[j] = 0\n\t\t}\n"},

	// The loop over the digits of a group moves to a function of its own. It uses
	// nothing but in and s, and sets nothing but off and acc.
	{digits, `
		off, acc, err := parseGroup(in, s)
		if err != nil {
			return Addr{}, err
		}
`},

	// The part after the main loop moves to a function of its own. It starts with a
	// copy of ip, which parseIPv6 does not use again.
	{"\n\t// Must have used entire string.\n", `
	return finishIPv6(in, s, zone, ip, i, ellipsis)
}

func parseGroup(in, s string) (int, uint32, error) {` + strings.ReplaceAll(digits, "return Addr{}, ", "return 0, 0, ") + `
	return off, acc, nil
}

func finishIPv6(in, s, zone string, given []byte, i, ellipsis int) (Addr, error) {
	ip := append([]byte(nil), given...)

	// Must have used entire string.
`},
}

// made returns what parse.go has to be for a Go release.
func made(t *testing.T, root string) []byte {
	dir := filepath.Join(root, "src", "net", "netip")
	found := map[string]string{}
	for _, name := range []string{"netip.go", "uint128.go"} {
		src, err := os.ReadFile(filepath.Join(dir, name))
		if err != nil {
			t.Fatal(err)
		}
		fset := token.NewFileSet()
		file, err := parser.ParseFile(fset, name, src, parser.SkipObjectResolution)
		if err != nil {
			t.Fatal(err)
		}
		for _, d := range file.Decls {
			start := d.Pos()
			var name string
			switch d := d.(type) {
			case *ast.FuncDecl:
				name = d.Name.Name
				if d.Recv != nil {
					name = types.ExprString(d.Recv.List[0].Type) + "." + name
				}
			case *ast.GenDecl:
				switch s := d.Specs[0].(type) {
				case *ast.TypeSpec:
					name = s.Name.Name
				case *ast.ValueSpec:
					name = s.Names[0].Name
				}
			}
			found[name] = string(src[fset.Position(start).Offset:fset.Position(d.End()).Offset])
		}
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
	code, err := format.Source([]byte(header + out))
	if err != nil {
		t.Fatal(err)
	}
	return code
}

// parse.go is exactly the edited source of the installed Go release.
func TestSource(t *testing.T) {
	root, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	want := made(t, strings.TrimSpace(string(root)))
	if *update {
		if err := os.WriteFile("parse.go", want, 0o644); err != nil {
			t.Fatal(err)
		}
	}
	got, err := os.ReadFile("parse.go")
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(got, want) {
		t.Error("parse.go is not the edited source of the installed Go release. If Go's source changed, check that every edit still keeps what the code does. Then run go test ./net/netip/parse -run TestSource -update")
	}
}

// same requires that ParseAddr returns what netip.ParseAddr returns.
func same(t *testing.T, s string) {
	t.Helper()
	got, err := ParseAddr(s)
	want, wantErr := netip.ParseAddr(s)
	if (err == nil) != (wantErr == nil) || err != nil && err.Error() != wantErr.Error() {
		t.Fatalf("ParseAddr(%q) returns the error %v, and netip.ParseAddr %v", s, err, wantErr)
	}
	if got.z.made != want.IsValid() || got.Is4() != want.Is4() || got.Is6() != want.Is6() || got.z.detail.zoneV6 != want.Zone() {
		t.Fatalf("ParseAddr(%q) = %+v, and netip.ParseAddr returns %v", s, got, want)
	}
	if err != nil {
		if got != (Addr{}) || want != (netip.Addr{}) {
			t.Fatalf("ParseAddr(%q) returns an address with its error", s)
		}
		return
	}
	bytes := want.As16()
	if got.addr != (uint128{binary64(bytes[:8]), binary64(bytes[8:])}) {
		t.Fatalf("ParseAddr(%q) = %+v, and netip.ParseAddr returns %v", s, got, want)
	}
}

func binary64(b []byte) (n uint64) {
	for _, x := range b {
		n = n<<8 | uint64(x)
	}
	return n
}

var addresses = []string{
	"", ".", ":", "%", "::", "::%", "::%a", "%::", ":::", "1::", "::1", "1:", ":1", "1::2::3",
	"0.0.0.0", "1.2.3.4", "255.255.255.255", "1.2.3", "1.2.3.4.5", "1..2.3", ".1.2.3", "1.2.3.", "01.2.3.4", "256.1.1.1", "1.2.3.4%a", "1.2.3.x",
	"2001:db8::68", "fe80::1cc0:3e8c:119f:c2e1%ens18", "1:2:3:4:5:6:7:8", "1:2:3:4:5:6:7:8:9", "1:2:3:4:5:6:7", "1:2:3:4:5:6:7::", "::2:3:4:5:6:7:8", "1::3:4:5:6:7:8", "1:2:3:4::5:6:7:8",
	"FFFF:abcd:EF01::", "12345::", "10000::", "g::", "1:g::", "1 ::", "1:2:3:4:5:6:7:8 ", "1::2%a%b",
	"::ffff:1.2.3.4", "::ffff:1.2.3.4%z", "1:2:3:4:5:6:1.2.3.4", "1:2:3:4:5:6:7:1.2.3.4", "1:2:3:4:5:1.2.3.4", "::1:2:3:4:5:6:7:1.2.3.4", "1:2:3:4:5:6::1.2.3.4", "::1:2:3:4:5:1.2.3.4", "::1:2:3:4:5:6:1.2.3.4",
	"::1.2.3", "::1.2.3.4.5", "::1.2.3.256", "::ffff.1.2.3", "::1.2.3.4:5", "::1.", "1.2.3.4::", "::%1.2.3.4", "::\x00", "::\xff%\xff",
}

// Texts of up to six characters from the ones that matter, and changes of longer
// texts: every cut, and every character replaced or added.
func TestSame(t *testing.T) {
	letters := []string{"0", "1", "9", "a", "F", "g", ".", ":", "%"}
	var short func(string, int)
	short = func(s string, left int) {
		same(t, s)
		if left > 0 {
			for _, c := range letters {
				short(s+c, left-1)
			}
		}
	}
	short("", 6)
	for _, s := range addresses {
		same(t, s)
		for i := range len(s) + 1 {
			same(t, s[:i])
			same(t, s[i:])
			for _, c := range append(letters, "::", ":1", "1.2.3.4", "ffff", "\x00", "\xff") {
				same(t, s[:i]+c+s[i:])
				if i < len(s) {
					same(t, s[:i]+c+s[i+1:])
				}
			}
		}
	}
}

func FuzzSame(f *testing.F) {
	for _, s := range addresses {
		f.Add(s)
	}
	f.Fuzz(same)
}
