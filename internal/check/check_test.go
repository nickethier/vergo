package check

import (
	"github.com/nickethier/vergo/internal/ir"
	"strings"
	"testing"
)

func TestDecode(t *testing.T) {
	p := &ir.Program{Inputs: []string{"bool"}, Result: "bool"}
	valid := `{"inputs":["bool"],"result":"bool","post":"out = .flag true"}`
	c, e := Decode([]byte(valid), p)
	if e != nil {
		t.Fatal(e)
	}
	for _, raw := range []string{valid + "{}", strings.Replace(valid, "bool", "uint64", 1), strings.Replace(valid, "out", "x0", 1), strings.Replace(valid, "post", "goal", 1), strings.Replace(valid, "out", "out\\n#eval", 1), strings.Replace(valid, "post", `post":"out", "post`, 1)} {
		if _, err := Decode([]byte(raw), p); err == nil {
			t.Errorf("accepted %s", raw)
		}
	}
	for _, proof := range []string{"", "sorry", "admit", "native_decide", "rfl\naxiom trusted : False", "exact sorryAx _ true", "#eval 5"} {
		if _, err := Source("", c, proof, nil); err == nil {
			t.Errorf("accepted %q", proof)
		}
	}
	s, err := Source("", c, "rfl", nil)
	if err != nil || !strings.Contains(s, "h0 : x0 ≤ 1") {
		t.Fatalf("%s %v", s, err)
	}
	for _, v := range [][]uint64{{2}, {}, {0, 1}} {
		if _, err := Source("", c, "", v); err == nil {
			t.Errorf("accepted witness %v", v)
		}
	}
}
func TestAudit(t *testing.T) {
	for _, out := range []string{"'checked' does not depend on any axioms", "'checked' depends on axioms: [propext, Classical.choice, Quot.sound]"} {
		if err := audit(out); err != nil {
			t.Fatal(err)
		}
	}
	for _, out := range []string{"", "'other' does not depend on any axioms", "'checked' depends on axioms: [sorryAx]", "'checked' depends on axioms: [propext, Evil]", "'checked' depends on axioms: [propext]\nextra"} {
		if audit(out) == nil {
			t.Fatal(out)
		}
	}
}
