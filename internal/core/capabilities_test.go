package core

import (
	"encoding/json"
	"testing"
)

func TestCapabilityWireCompatibility(t *testing.T) {
	for _, tc := range []struct {
		fixture, name string
		version       int
		want          capabilities
	}{
		{"m11_composition", "Count", 1, valueIR},
		{"m11_composition", "Zero", 1, valueIR | sliceWriter},
		{"m12_conditional_mutation", "Counter.IncIf", 2, branchStores | receiverWriter},
		{"m13_control_flow", "Countdown", 3, explicitFuel | loopControl},
		{"m16_memory", "Meta.Copy", 4, pairSnapshots},
		{"m17_storage", "Shift", 5, backingStorage},
		{"m17_storage", "Pgids.Merge", 5, backingStorage | loopControl},
		{"m18_maps", "Increment", 6, pairSnapshots | mapSnapshots},
		{"m22_unwind", "Recover", 10, unwindOutcome},
		{"m43_range", "Sum", 43, valueIR | mapOrderWitness},
	} {
		t.Run(tc.name, func(t *testing.T) {
			p, err := Load("../../testdata/conformance/"+tc.fixture, ".", tc.name)
			if err != nil {
				t.Fatal(err)
			}
			data, err := json.Marshal(p)
			if err != nil {
				t.Fatal(err)
			}
			var q Program
			if err := json.Unmarshal(data, &q); err != nil {
				t.Fatal(err)
			}
			if err := Validate(&q); err != nil {
				t.Fatal(err)
			}
			if q.Version != tc.version || q.capabilities() != tc.want {
				t.Fatalf("version %d capabilities %b, want %d and %b", q.Version, q.capabilities(), tc.version, tc.want)
			}
		})
	}
}

func TestUnsupportedCapabilities(t *testing.T) {
	if wireVersion(pairSnapshots|unwindOutcome) != 0 {
		t.Fatal("invented a wire tag for an unsupported combination")
	}
	p, err := Load("../../testdata/conformance/m11_composition", ".", "Count")
	if err != nil {
		t.Fatal(err)
	}
	storage, err := Load("../../testdata/conformance/m17_storage", ".", "Spare")
	if err != nil {
		t.Fatal(err)
	}
	p.Callees = []*Program{storage}
	if Validate(p) == nil {
		t.Fatal("admitted a standalone storage program as a nested callee")
	}
	p.Callees = nil
	for _, version := range []int{-1, 0, 7, 8, 9, 11, 1 << 30} {
		p.Version = version
		if Validate(p) == nil || p.capabilities() != 0 {
			t.Fatalf("accepted reserved version %d", version)
		}
	}
	for _, p := range []*Program{
		{Version: 2}, {Version: 3}, {Version: 4, Writable: true},
		{Version: 5, Recursive: true}, {Version: 6, ReadOnlyReceiver: true},
		{Version: 10, Step: &Node{}}, {Version: 1, Writable: true, WritableReceiver: true},
	} {
		if p.checkCapabilities(true) == nil {
			t.Fatalf("accepted incompatible features %+v", p)
		}
	}
}
