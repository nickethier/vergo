package core_test

import (
	"image"
	"net/netip"
	"os/exec"
	"reflect"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func pointValue(p image.Point) core.Value {
	return fields(uint64(p.X), uint64(p.Y))
}

func rectValue(r image.Rectangle) core.Value {
	return core.Value{Fields: []core.Value{pointValue(r.Min), pointValue(r.Max)}}
}

func TestImageRectangleRecords(t *testing.T) {
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			names := []string{"Rectangle.Canon", "Rectangle.Intersect", "Rectangle.Union", "Rectangle.Add", "Rectangle.Eq"}
			programs, err := core.LoadRoots(".", "image", names)
			if err != nil {
				t.Fatal(err)
			}
			rects := []image.Rectangle{
				{},
				{Min: image.Pt(4, -5), Max: image.Pt(-2, 4)},
				image.Rect(-2, -5, 4, 4),
				image.Rect(1, 2, 6, 9),
				image.Rect(20, 30, 21, 40),
			}
			for _, r := range rects {
				for _, s := range rects {
					cases := []struct {
						args []core.Value
						want core.Value
					}{
						{[]core.Value{rectValue(r)}, rectValue(r.Canon())},
						{[]core.Value{rectValue(r), rectValue(s)}, rectValue(r.Intersect(s))},
						{[]core.Value{rectValue(r), rectValue(s)}, rectValue(r.Union(s))},
						{[]core.Value{rectValue(r), pointValue(s.Min)}, rectValue(r.Add(s.Min))},
						{[]core.Value{rectValue(r), rectValue(s)}, core.Value{Word: bitWord(r.Eq(s))}},
					}
					for i, tc := range cases {
						got, err := core.Eval(programs[i], tc.args)
						if err != nil || !reflect.DeepEqual(got, []core.Value{tc.want}) {
							t.Fatalf("%s with %v: got %v, %v, want %v", names[i], tc.args, got, err, tc.want)
						}
					}
				}
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			probes := []string{
				"⟨⟨4,-5⟩,⟨-2,4⟩⟩ = ⟨⟨-2,-5⟩,⟨4,4⟩⟩",
				"⟨⟨-2,-5⟩,⟨4,4⟩⟩ ⟨⟨1,2⟩,⟨6,9⟩⟩ = ⟨⟨1,2⟩,⟨4,4⟩⟩",
				"⟨⟨-2,-5⟩,⟨4,4⟩⟩ ⟨⟨1,2⟩,⟨6,9⟩⟩ = ⟨⟨-2,-5⟩,⟨6,9⟩⟩",
				"⟨⟨-2,-5⟩,⟨4,4⟩⟩ ⟨1,2⟩ = ⟨⟨-1,-3⟩,⟨5,6⟩⟩",
				"⟨⟨-2,-5⟩,⟨4,4⟩⟩ ⟨⟨-2,-5⟩,⟨4,5⟩⟩ = false",
			}
			for i, p := range programs {
				t.Run(names[i], func(t *testing.T) {
					model, err := core.Render(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					audit := "\nexample : implementation " + probes[i] + " := by decide\ntheorem checked : Agreement := validated\n#print axioms checked\n"
					if _, out, err := check.Run(model + audit); err != nil {
						t.Fatalf("%v\n%.1000s", err, out)
					}
				})
			}
		})
	}
}

func TestRejectInvalidNestedRecordSchemas(t *testing.T) {
	const outer, inner = "record:Outer", "record:Inner"
	boolReturn := &core.Node{Kind: "return", Values: []*core.Expr{{Op: "const", Type: "bool", Value: "true"}}}
	for _, tc := range []struct {
		name    string
		records map[string]core.Record
	}{
		{"missing dependency", map[string]core.Record{
			outer: {Fields: []core.Field{{Name: "X", Type: inner}}},
		}},
		{"cyclic dependency", map[string]core.Record{
			outer: {Fields: []core.Field{{Name: "X", Type: inner}}},
			inner: {Fields: []core.Field{{Name: "X", Type: outer}}},
		}},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p := &core.Program{Version: 1, Bits: 64, Records: tc.records, Results: []string{"bool"}, Entry: boolReturn}
			if core.Validate(p) == nil {
				t.Fatalf("accepted %s", tc.name)
			}
		})
	}
	p := &core.Program{
		Version: 1, Bits: 64, Inputs: []string{outer, outer}, Results: []string{"bool"},
		Records: map[string]core.Record{
			outer: {Fields: []core.Field{{Name: "X", Type: inner}}},
			inner: {Fields: []core.Field{{Name: "X", Type: "[]uint64"}}},
		},
		Entry: &core.Node{Kind: "return", Values: []*core.Expr{
			{Op: "==", Type: "bool", Args: []*core.Expr{{Op: "arg", Type: outer}, {Op: "arg", Type: outer, ID: 1}}},
		}},
	}
	if core.Validate(p) == nil {
		t.Fatal("accepted comparison of records containing a nested slice")
	}
}

func TestNetipPrefixBitsRecord(t *testing.T) {
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, ".", "net/netip", "Prefix.Bits")
			for _, tc := range []struct {
				prefix              netip.Prefix
				hi, lo, zone, count uint64 // count is the stored prefix length plus one.
			}{
				{netip.Prefix{}, 0, 0, 0, 0},
				{netip.MustParsePrefix("192.0.2.1/24"), 0, 0xffffc0000201, 1, 25},
				{netip.MustParsePrefix("2001:db8::1/128"), 0x20010db800000000, 1, 2, 129},
			} {
				addr := core.Value{Fields: []core.Value{fields(tc.hi, tc.lo), {Word: tc.zone}}}
				in := core.Value{Fields: []core.Value{addr, {Word: tc.count}}}
				got, err := core.Eval(p, []core.Value{in})
				if err != nil || !reflect.DeepEqual(got, []core.Value{{Word: uint64(tc.prefix.Bits())}}) {
					t.Fatalf("Prefix.Bits(%v) = %v, %v, want %d", tc.prefix, got, err, tc.prefix.Bits())
				}
			}
			if _, err := exec.LookPath("lean"); err != nil {
				t.Skip("Lean required")
			}
			model, err := core.Render(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			audit := "\nexample : implementation ⟨⟨⟨0,0⟩,0⟩,0⟩ = -1 := by decide\n"
			audit += "example : implementation ⟨⟨⟨0,281473902969345⟩,1⟩,25⟩ = 24 := by decide\n"
			audit += "theorem checked : Agreement := validated\n#print axioms checked\n"
			if _, out, err := check.Run(model + audit); err != nil {
				t.Fatalf("%v\n%.1000s", err, out)
			}
		})
	}
}
