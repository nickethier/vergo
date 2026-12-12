package check

import (
	"slices"
	"strings"
	"testing"
)

func TestDecodeSignature(t *testing.T) {
	const valid = `{"inputs":["bool"],"result":"bool","post":"out = .flag true"}`
	decode := func(raw string) (Contract, error) {
		return DecodeSignature([]byte(raw), []string{"bool"}, "bool")
	}
	c, err := decode(valid)
	if err != nil || c.Result != "bool" || !slices.Equal(c.Inputs, []string{"bool"}) || c.Post != "out = .flag true" {
		t.Fatalf("%+v %v", c, err)
	}
	for _, raw := range []string{
		valid + "{}",
		strings.Replace(valid, "bool", "uint64", 1),
		strings.Replace(valid, `"result":"bool"`, `"result":"uint64"`, 1),
		strings.Replace(valid, "out", "x0", 1),
		strings.Replace(valid, "out", "outcome", 1),
		strings.Replace(valid, "post", "goal", 1),
		strings.Replace(valid, "post", "Post", 1),
		strings.Replace(valid, "out", `out\n#eval`, 1),
		strings.Replace(valid, "post", `post":"out", "post`, 1),
	} {
		if _, err := decode(raw); err == nil {
			t.Errorf("accepted %s", raw)
		}
	}
}

func TestInputs(t *testing.T) {
	for _, bad := range []string{"-1", "1,", "1, ,2", "18446744073709551616"} {
		if _, err := Inputs(bad); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
	xs, err := Inputs("0, 18446744073709551615")
	if err != nil || !slices.Equal(xs, []uint64{0, ^uint64(0)}) {
		t.Fatalf("%v %v", xs, err)
	}
	empty, err := Inputs("")
	if err != nil || empty == nil || len(empty) != 0 {
		t.Fatalf("expected non-nil empty witness, got %v %v", empty, err)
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
