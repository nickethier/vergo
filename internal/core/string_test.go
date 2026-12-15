package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"os/exec"
	"slices"
	"strings"
	"testing"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const stringFixture = "../../testdata/conformance/m15_strings"

func stringValue(s string) core.Value {
	v := core.Value{Slice: make([]uint64, len(s))}
	for i := 0; i < len(s); i++ {
		v.Slice[i] = uint64(s[i])
	}
	return v
}

func TestStringDecoder(t *testing.T) {
	t.Setenv("GOOS", "linux")
	// All leading bytes, plus valid boundary scalars, malformed sequences
	// and every truncation of each multibyte case.
	corpus := []string{"", "ASCII", "\uFFFDx", "\U0001f680!"}
	probesEnd := len(corpus)
	for i := 0; i < 256; i++ {
		corpus = append(corpus, string([]byte{byte(i), 0x80, 0x80, 0x80}))
	}
	for _, s := range []string{
		"\u0080", "\u07ff", "\u0800", "\ud7ff", "\ue000", "\ufffd", "\uffff", "\U00010000", "\U0010ffff",
		"\xc0\x80", "\xe0\x9f\xbf", "\xed\xa0\x80", "\xf0\x8f\xbf\xbf", "\xf4\x90\x80\x80",
		"\xc2x", "\xe2\x82x", "\xf0\x90\x80x",
	} {
		for i := 1; i <= len(s); i++ {
			corpus = append(corpus, s[:i])
		}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			p := evalLoad(t, stringFixture, ".", "Decode")
			var probes strings.Builder
			for i, s := range corpus {
				r, n := utf8.DecodeRuneInString(s)
				arg := stringValue(s)
				out, err := core.Eval(p, []core.Value{arg})
				if err != nil || len(out) != 2 || out[0].Word != uint64(r) || out[1].Word != uint64(n) {
					t.Fatalf("%x: got %v %v, want %U/%d", s, out, err, r, n)
				}
				if i < probesEnd || i >= probesEnd+256 {
					for _, f := range []string{"implementation", "interpreted"} {
						fmt.Fprintf(&probes, "\nexample : %s %s = .done (%d, %d) := by decide\n", f, leanNatList(arg.Slice), r, n)
					}
				}
			}
			if _, err := exec.LookPath("lean"); err == nil {
				model, err := core.Render(p, "auto")
				if err != nil {
					t.Fatal(err)
				}
				if _, out, err := check.Run(model + probes.String() + pageOracleAudit); err != nil {
					t.Fatalf("%v: %.1200s", err, out)
				}
			}
		})
	}
}

func TestStringBoundary(t *testing.T) {
	load := func(name string) *core.Program {
		p := evalLoad(t, stringFixture, ".", name)
		data, err := json.Marshal(p)
		if err != nil {
			t.Fatal(err)
		}
		var q core.Program
		if err := json.Unmarshal(data, &q); err != nil {
			t.Fatal(err)
		}
		if err := core.Validate(&q); err != nil {
			t.Fatal(err)
		}
		return &q
	}
	p := load("Window")
	src := "\x00€\xff"
	for i := -1; i <= len(src)+1; i++ {
		for j := -1; j <= len(src)+1; j++ {
			arg := stringValue(src)
			got, err := core.Eval(p, []core.Value{arg, {Word: uint64(i)}, {Word: uint64(j)}})
			if i < 0 || j < i || j > len(src) {
				if !errors.Is(err, core.ErrInvalid) {
					t.Fatalf("accepted [%d:%d]", i, j)
				}
				continue
			}
			if err != nil || len(got) != 1 || !slices.Equal(got[0].Slice, stringValue(src[i:j]).Slice) {
				t.Fatalf("[%d:%d] got %v %v", i, j, got, err)
			}
			if i < j {
				got[0].Slice[0] ^= 1
				if arg.Slice[i] != uint64(src[i]) {
					t.Fatal("aliased string result")
				}
			}
		}
	}
	p.Entry.Checks = nil
	if core.Validate(p) == nil {
		t.Fatal("accepted unchecked substring")
	}
	p = load("Window")
	p.Entry.Checks[0].Args[2].ID = 1
	if core.Validate(p) == nil {
		t.Fatal("accepted check with different upper bound")
	}
	p = load("Literal")
	for _, s := range []string{"\xff\x00", "\ufffd\x00", "\xff", "\x00\xff"} {
		got, err := core.Eval(p, []core.Value{stringValue(s)})
		if err != nil || (got[0].Word == 1) != (s == "\xff\x00") {
			t.Fatalf("literal %x: %v %v", s, got, err)
		}
	}
	if _, err := core.Eval(p, []core.Value{{Slice: []uint64{256}}}); !errors.Is(err, core.ErrInvalid) {
		t.Fatal("accepted non-byte")
	}
	p.Entry.Values[0].Args[1].Value = "ff0"
	if core.Validate(p) == nil {
		t.Fatal("accepted malformed literal")
	}
	for _, name := range []string{"At", "Tail"} {
		p = load(name)
		got, err := core.Eval(p, []core.Value{stringValue(src), {Word: 2}})
		if err != nil || name == "At" && got[0].Word != uint64(src[2]) || name == "Tail" && !slices.Equal(got[0].Slice, stringValue(src[2:]).Slice) {
			t.Fatalf("%s: %v %v", name, got, err)
		}
	}
}
