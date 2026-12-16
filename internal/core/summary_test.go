package core

import (
	"encoding/json"
	"reflect"
	"testing"
)

func TestEffectSummaryReplay(t *testing.T) {
	for _, tc := range []struct {
		fixture, name              string
		first                      parameterAccess
		writes, panic, fuel, alloc bool
	}{
		{"m11_composition", "Zero", exclusiveBorrow, true, true, false, false},
		{"m17_storage", "Shift", stableBorrow, false, true, false, true},
		{"m22_unwind", "Cleanup", exclusiveBorrow, true, true, false, false},
		{"m22_unwind", "Recover", exclusiveBorrow, true, false, false, false},
		{"m24_composition", "Score", stableBorrow, false, true, true, false},
		{"m24_composition", "Repeat", byValue, false, false, true, false},
		{"m24_composition", "Tick", byValue, true, true, false, false},
		{"m24_composition", "Update", byValue, true, false, false, false},
		{"m33_strings", "Join", byValue, false, false, false, true},
		{"m33_strings", "Snapshot", stableBorrow, false, false, false, true},
		{"m33_strings", "Before", byValue, false, false, false, false},
		{"m33_strings", "Find", byValue, false, false, true, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := Load("../../testdata/conformance/"+tc.fixture, ".", tc.name)
			if err != nil {
				t.Fatal(err)
			}
			raw, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			var restored Program
			if err := json.Unmarshal(raw, &restored); err != nil {
				t.Fatal(err)
			}
			if err := Validate(&restored); err != nil {
				t.Fatal(err)
			}
			s := summarizeEffects(&restored)
			if !reflect.DeepEqual(s, summarizeEffects(p)) || s.Parameters[0] != tc.first || s.WritesMemory != tc.writes || s.MayPanic != tc.panic || s.MayExhaust != tc.fuel || s.Allocates != tc.alloc || s.ReadsMemory != (tc.first != byValue || p.HasMemoryPair()) {
				t.Fatalf("unexpected effects %+v", s)
			}
			if p.HasMemoryPair() && (s.Parameters[2] != sharedSnapshot || s.Parameters[3] != sharedSnapshot) {
				t.Fatalf("missing alias effects %+v", s)
			}
			if p.HasStorage() { // Storage exposes both failures and fuel exhaustion as none.
				return
			}
			_, abi, err := RenderWithInterface(&restored, "auto")
			if err != nil || abi.MayPanic != s.MayPanic || abi.MayExhaust != s.MayExhaust {
				t.Fatalf("receipt disagrees: %+v %v", abi, err)
			}
		})
	}
}

func TestEffectSummaryChangedCallee(t *testing.T) {
	p, err := Load("../../testdata/conformance/m19_specialization", ".", "Mixed")
	if err != nil {
		t.Fatal(err)
	}
	if !summarizeEffects(p).totalScalarHelper() {
		t.Fatal("expected a total graph")
	}
	q := p.Callees[0]
	for len(q.Callees) > 0 {
		q = q.Callees[0]
	}
	// Insert a discarded check in a leaf without changing the signature.
	x := &Expr{Op: "arg", Type: q.Inputs[0]}
	div := &Expr{Op: "/", Type: x.Type, Args: []*Expr{x, x}}
	q.Entry.Checks = append(q.Entry.Checks, div)
	if err := Validate(p); err != nil {
		t.Fatal(err)
	}
	if s := summarizeEffects(p); !s.MayPanic || !s.SingleScalar || s.totalScalarHelper() {
		t.Fatalf("lost discarded call effect %+v", s)
	}
	_, abi, err := RenderWithInterface(p, "auto")
	if err != nil || !abi.MayPanic {
		t.Fatalf("lost transitive panic in receipt %+v: %v", abi, err)
	}
}

func TestEffectSummaryTransitiveFuel(t *testing.T) {
	// Sort delegates the loop to pdqsortOrdered, which also calls itself.
	p, err := Load(".", "slices", "Sort")
	if err != nil {
		t.Fatal(err)
	}
	if p.Step != nil || p.Recursive {
		t.Fatal("expected a loop-free entry point")
	}
	s := summarizeEffects(p)
	if !s.MayExhaust || !s.ReadsMemory || !s.WritesMemory || s.Parameters[0] != exclusiveBorrow {
		t.Fatalf("lost transformer effects %+v", s)
	}
	_, abi, err := RenderWithInterface(p, "sort")
	if err != nil || !abi.MayExhaust {
		t.Fatalf("lost transitive fuel in receipt: %v", err)
	}
}
