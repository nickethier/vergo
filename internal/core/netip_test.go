package core_test

import (
	"encoding/binary"
	"net/netip"
	"os"
	"path/filepath"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

// Construct model inputs only through the public API. In particular, As16
// exposes the mapped encoding of an IPv4 address without unsafe or linkname.
func addressValue(a netip.Addr) core.Value {
	b := a.As16()
	var token uint64
	switch {
	case a.Is4():
		token = 1
	case a.Zone() == "eth0":
		token = 3
	case a.Zone() == "eth1":
		token = 4
	case a.Is6():
		token = 2
	}
	return core.Value{Fields: []core.Value{fields(binary.BigEndian.Uint64(b[:8]), binary.BigEndian.Uint64(b[8:])), {Word: token}}}
}

func networkValue(p netip.Prefix) core.Value {
	return core.Value{Fields: []core.Value{addressValue(p.Addr()), {Word: uint64(p.Bits() + 1)}}}
}

func TestNetipPublicMethods(t *testing.T) {
	addrs := []netip.Addr{{}}
	for _, s := range []string{"0.0.0.0", "192.0.2.1", "192.0.2.254", "192.0.3.1", "255.255.255.255", "::", "::1", "::ffff:192.0.2.1", "2001:db8::1", "2001:db8:0:0:8000::1", "2001:db8:0:1::", "fe80::1%eth0", "fe80::1%eth1", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff"} {
		addrs = append(addrs, netip.MustParseAddr(s))
	}
	prefixes := []netip.Prefix{{}, netip.PrefixFrom(addrs[2], 33)}
	for _, s := range []string{"0.0.0.0/0", "192.0.2.254/24", "192.0.2.1/25", "192.0.2.128/25", "192.0.2.1/32", "255.255.255.255/32", "::/0", "::ffff:0:0/96", "::ffff:192.0.2.1/128", "2001:db8::1/63", "2001:db8::1/64", "2001:db8:0:0:8000::1/65", "fe80::1/128", "::1/127", "ffff:ffff:ffff:ffff:ffff:ffff:ffff:ffff/128"} {
		prefixes = append(prefixes, netip.MustParsePrefix(s))
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			roots, err := core.LoadRoots(".", "net/netip", []string{"Addr.Next", "Addr.Prev", "Addr.Prefix", "Prefix.Contains", "Prefix.Overlaps"})
			if err != nil {
				t.Fatal(err)
			}
			check := func(i int, args []core.Value, want ...core.Value) {
				t.Helper()
				got, err := core.Eval(roots[i], args)
				if err != nil || !reflect.DeepEqual(got, want) {
					t.Fatalf("%s(%v) got %v, %v want %v", roots[i].Function, args, got, err, want)
				}
			}
			for _, a := range addrs {
				check(0, []core.Value{addressValue(a)}, addressValue(a.Next()))
				check(1, []core.Value{addressValue(a)}, addressValue(a.Prev()))
				for _, n := range []int{-1, 0, 1, 31, 32, 33, 63, 64, 65, 96, 127, 128, 129} {
					p, err := a.Prefix(n)
					check(2, []core.Value{addressValue(a), {Word: uint64(n)}}, networkValue(p), core.Value{Word: bitWord(err != nil)})
				}
			}
			for _, p := range prefixes {
				for _, a := range addrs {
					check(3, []core.Value{networkValue(p), addressValue(a)}, core.Value{Word: bitWord(p.Contains(a))})
				}
				for _, q := range prefixes {
					check(4, []core.Value{networkValue(p), networkValue(q)}, core.Value{Word: bitWord(p.Overlaps(q))})
				}
			}
		})
	}
}

func TestOpaqueBoundaries(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for name, body := range map[string]string{"go.mod": testutil.GoMod("probe"), "x.go": `package probe
import ("errors"; "net/netip"; "unique")
type State struct{ N uint32 }
type Detail struct{ z unique.Handle[bool] }
var global netip.Addr
func Set(a netip.Addr) {global=a}
func (s State) Unknown() netip.Addr {return global}
func (s State) Eq() bool {return errors.New("a")==errors.New("a")}
func (s State) Text() string {return errors.New("bad").Error()}
func (s State) Other(d Detail) bool {return d.z==d.z}
func (s State) Inc() State {s.N++;return s}
`} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(body), 0600); err != nil {
			t.Fatal(err)
		}
	}
	for _, name := range []string{"State.Unknown", "State.Eq", "State.Text", "State.Other"} {
		if _, err := core.Load(dir, ".", name); err == nil {
			t.Fatalf("accepted %s", name)
		}
	}
	p := evalLoad(t, dir, ".", "State.Inc")
	if _, err := core.Eval(p, []core.Value{fields(1 << 32)}); err == nil {
		t.Fatal("accepted out of range uint32")
	}
	got, err := core.Eval(p, []core.Value{fields(1<<32 - 1)})
	if err != nil || !reflect.DeepEqual(got, []core.Value{fields(0)}) {
		t.Fatalf("uint32 wrap: %v %v", got, err)
	}
}
