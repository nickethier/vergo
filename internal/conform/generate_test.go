package conform

import (
	"errors"
	"math"
	"reflect"
	"slices"
	"testing"
)

func generatorPlan() Plan {
	return Plan{Target: "take", Package: "example.org/quota", Function: "Quota.Take", Platform: "linux/amd64", Bits: 64, Receiver: true, Inputs: []Field{
		{Path: "input[0].Remaining", Type: "uint64", Bits: 64},
		{Path: "input[1]", Type: "uint64", Bits: 64},
	}}
}

func TestGenerateStableCases(t *testing.T) {
	run := func(p Plan, seed uint64, n int) []Case {
		t.Helper()
		b, err := Generate(p, GenerateOptions{Seed: seed, Samples: n})
		if err != nil || b.Attempts != n || len(b.Cases) != n || len(b.Discarded) != 0 {
			t.Fatalf("unexpected batch %+v, err=%v", b, err)
		}
		return b.Cases
	}
	p := generatorPlan()
	cases := run(p, 42, 11)
	const max = "18446744073709551615"
	const prev = "18446744073709551614"
	want := [][]string{
		{"0", "0"}, {"1", "1"}, {"1", "0"}, {"1", "2"},
		{max, max}, {prev, prev}, {"9223372036854775807", "9223372036854775807"}, {"9223372036854775808", "9223372036854775808"},
		{max, prev}, {prev, max}, {"18438207015023284073", "14703199900470186874"},
	}
	for i, c := range cases {
		if !slices.Equal(c.Inputs, want[i]) {
			t.Errorf("v%d case %d = %v, want %v", GeneratorVersion, i, c.Inputs, want[i])
		}
	}
	other := p
	other.Target = "other"
	if reflect.DeepEqual(cases, run(other, 42, 11)) || reflect.DeepEqual(cases, run(p, 43, 11)) {
		t.Error("different targets or seeds reused the same stream")
	}
	if !reflect.DeepEqual(cases, run(p, 42, 50)[:11]) {
		t.Error("changing generation order or sample count perturbed prefix")
	}
}

func TestGenerateWidths(t *testing.T) {
	for _, tc := range []struct {
		bits                     int
		platform, min, max, umax string
	}{
		{32, "linux/386", "-2147483648", "2147483647", "4294967295"},
		{64, "linux/amd64", "-9223372036854775808", "9223372036854775807", "18446744073709551615"},
	} {
		p := Plan{Target: "bounds", Function: "Bounds", Package: "example.org/arith", Bits: tc.bits, Platform: tc.platform, Inputs: []Field{
			{Path: "input[0]", Type: "int", Bits: tc.bits, Signed: true},
			{Path: "input[1]", Type: "uint", Bits: tc.bits},
			{Path: "input[2]", Type: "bool", Bits: 1},
			{Path: "input[3]", Type: "int8", Bits: 8, Signed: true},
		}}
		b, err := Generate(p, GenerateOptions{Seed: 42, Samples: 128})
		if err != nil {
			t.Fatal(err)
		}
		for i, want := range [][]string{{tc.min, "-1", "0", tc.max}, {"0", tc.umax}, {"true", "false"}, {"-128", "-127", "-1", "0", "126", "127"}} {
			for _, v := range want {
				if !slices.ContainsFunc(b.Cases, func(c Case) bool { return c.Inputs[i] == v }) {
					t.Errorf("%s input %d never sampled %s", tc.platform, i, v)
				}
			}
		}
	}
}

func TestGenerateAdmission(t *testing.T) {
	p := generatorPlan()
	opts := GenerateOptions{Samples: 2, MaxAttempts: 4, Admit: func(c Case) (string, error) {
		if c.Inputs[1] == "0" {
			return "zero request", nil
		}
		c.Inputs[1] = "mutated"
		return "", nil
	}}
	b, err := Generate(p, opts)
	if err != nil || b.Attempts != 4 || b.Discarded["zero request"] != 2 || len(b.Cases) != 2 || b.Cases[0].ID != "2" || b.Cases[1].ID != "4" || b.Cases[1].Inputs[1] != "2" {
		t.Fatalf("lost admitted over-quota case or miscounted attempts: %+v, %v", b, err)
	}
	opts.Admit = func(Case) (string, error) { return "impossible", nil }
	b, err = Generate(p, opts)
	if !errors.Is(err, ErrAttempts) || b.Attempts != 4 || b.Discarded["impossible"] != 4 || len(b.Cases) != 0 {
		t.Fatalf("budget: %+v, %v", b, err)
	}
	opts.MaxAttempts = 0
	b, err = Generate(p, opts)
	if !errors.Is(err, ErrAttempts) || b.Attempts != 20 {
		t.Fatalf("default budget: %+v, %v", b, err)
	}
	failure := errors.New("predicate failed")
	opts.Admit = func(Case) (string, error) { return "", failure }
	b, err = Generate(p, opts)
	if !errors.Is(err, failure) || b.Attempts != 1 || len(b.Discarded) != 0 {
		t.Fatalf("admission failure: %+v, %v", b, err)
	}
	for _, bad := range []GenerateOptions{{}, {Samples: 1, MaxAttempts: -1}, {Samples: math.MaxInt}} {
		if _, err := Generate(p, bad); err == nil {
			t.Errorf("accepted invalid budget %+v", bad)
		}
	}
}

func TestGenerateRejectsInvalidWidth(t *testing.T) {
	p := generatorPlan()
	p.Inputs[0].Bits = 0
	if _, err := Generate(p, GenerateOptions{Samples: 1}); err == nil {
		t.Error("zero-width field accepted")
	}
}
