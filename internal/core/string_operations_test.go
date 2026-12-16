package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const stringOperationsFixture = "../../testdata/conformance/m33_strings"

// A range over a malformed sequence advances one byte. A valid literal
// replacement rune produces the same scalar but advances three bytes.
func TestStringOperations(t *testing.T) {
	t.Setenv("GOOS", "linux")
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			for _, name := range []string{"Find", "Count", "Copy", "Before", "Snapshot"} {
				t.Run(name, func(t *testing.T) {
					checkStringOperation(t, name)
				})
			}
		})
	}
}

func checkStringOperation(t *testing.T, name string) {
	t.Helper()
	p := evalLoad(t, stringOperationsFixture, ".", name)
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var q core.Program
	if err := json.Unmarshal(data, &q); err != nil {
		t.Fatal(err)
	}
	model, err := core.Render(&q, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if original, err := core.Render(p, "auto"); err != nil || original != model {
		t.Fatalf("render changed on replay: %v", err)
	}
	var probes strings.Builder
	probe := func(input, want string) {
		for _, fn := range []string{"implementation", "interpreted"} {
			fmt.Fprintf(&probes, "\nexample : %s %s = %s := by decide\n", fn, input, want)
		}
	}
	corpus := []string{
		"", "a", "a\x00", "πx", "€x", "🚀x",
		"\xffx", "\ufffdx", "\xf0\x90\x80", "\xed\xa0\x80x",
		"\xe0\x9f\xbfx", "\xf4\x90\x80\x80x", "\x00x", "\xf4\x8f\xbf\xbf", "\xc2\x80",
		"aπ", "a€", "a🚀",
	}
	for i, s := range corpus {
		a := stringValue(s)
		suffix := "a"
		if i%2 == 0 {
			suffix = "\xff"
		}
		input := leanNatList(a.Slice)
		args := []core.Value{a}
		var want core.Value
		var output string
		fuel := 0
		switch name {
		case "Find", "Count":
			target := 'x'
			if name == "Find" {
				switch s {
				case "\xf0\x90\x80", "\xf4\x90\x80\x80x":
					target = utf8.RuneError
				case "aπ", "a€", "a🚀":
					target, _ = utf8.DecodeRuneInString(s[1:])
				}
				args = append(args, core.Value{Word: uint64(target)})
				input += fmt.Sprintf(" %d", target)
			}
			result := utf8.RuneCountInString(s)
			fuel = result + 1
			if name == "Find" {
				result = strings.IndexRune(s, target)
				if result >= 0 {
					fuel = utf8.RuneCountInString(s[:result]) + 1
				}
			}
			want.Word = uint64(result)
			output = fmt.Sprintf(".done (%d)", result)
			probe(fmt.Sprintf("%s %d", input, fuel-1), ".exhausted")
			input += fmt.Sprintf(" %d", fuel)
		case "Snapshot":
			want = stringValue(s)
			output = leanNatList(want.Slice)
		case "Before", "Copy":
			b := stringValue(suffix)
			args = append(args, b)
			input += " " + leanNatList(b.Slice)

			if name == "Before" {
				output = fmt.Sprint(s < suffix)
				if s < suffix {
					want.Word = 1
				}
			} else {
				want = stringValue(s + suffix)
				output = leanNatList(want.Slice)
			}
		}
		probe(input, output)
		for _, program := range []*core.Program{p, &q} {
			if fuel > 0 {
				short, err := core.ExecuteFuel(program, args, fuel-1)
				if err != nil || short.Status != core.Exhausted {
					t.Fatalf("input %x short budget: %v %v", s, short, err)
				}
			}
			out, err := core.ExecuteFuel(program, args, fuel)
			if err != nil || out.Status != core.Returned || len(out.Results) != 1 || out.Results[0].Word != want.Word || !slices.Equal(out.Results[0].Slice, want.Slice) {
				t.Fatalf("%x: got %v %v, want %v", s, out, err, want)
			}
			if name == "Snapshot" && len(s) > 0 {
				out.Results[0].Slice[0] ^= 1
				if a.Slice[0] != uint64(s[0]) {
					t.Fatal("conversion aliases input")
				}
			}
		}
	}
	if _, err := exec.LookPath("lean"); err == nil {
		if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
			t.Fatalf("%v: %.1200s", err, out)
		}
	}
}

func TestStringOperationsValidation(t *testing.T) {
	p := evalLoad(t, stringOperationsFixture, ".", "Copy")
	if core.ModelAssumptions([]*core.Program{p})["string_allocation"] == "" {
		t.Fatal("missing allocation assumption")
	}
	p.Entry.Values[0].Args[1].Args[0] = p.Entry.Values[0].Args[0]
	if core.Validate(p) == nil {
		t.Fatal("accepted string to string byte conversion")
	}
}

// Even when replayed IR supplies an offset that range itself cannot reach,
// both primitives have a defined result and never narrow an arbitrary index.
func TestStringIteratorOffsets(t *testing.T) {
	p := evalLoad(t, stringOperationsFixture, ".", "Join")
	p.Inputs = []string{"string", "int"}
	p.Results = []string{"int32", "int"}
	operands := []*core.Expr{{Op: "arg", Type: "string"}, {Op: "arg", Type: "int", ID: 1}}
	p.Entry.Values = []*core.Expr{{Op: "decode-rune", Type: "int32", Args: operands}, {Op: "next-offset", Type: "int", Args: operands}}
	model, err := core.Render(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	var probes strings.Builder
	for _, i := range []int{-1, 1, 2} {
		args := []core.Value{stringValue("x"), {Word: uint64(i)}}
		results, err := core.Eval(p, args)
		if err != nil || len(results) != 2 || results[0].Word != utf8.RuneError || results[1].Word != uint64(i) {
			t.Fatalf("offset %d: %v %v", i, results, err)
		}
		for _, fn := range []string{"implementation", "interpreted"} {
			fmt.Fprintf(&probes, "\nexample : %s [120] (%d) = (65533, %d) := by decide\n", fn, i, i)
		}
	}
	if _, err := exec.LookPath("lean"); err == nil {
		if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
			t.Fatalf("%v: %.1200s", err, out)
		}
	}
}
