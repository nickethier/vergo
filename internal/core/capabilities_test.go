package core

import (
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"reflect"
	"strings"
	"testing"
)

func TestCapabilityWireCompatibility(t *testing.T) {
	// SHA-256 of json.Marshal after loading each fixture on the #63
	// baseline (1ac18ff). Guard against synchronized reader/writer drift.
	raw, err := os.ReadFile("testdata/wire.sha256")
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOOS", "linux")
	for arch, bits := range map[string]int{"386": 32, "amd64": 64} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			checkWireRoles(t, arch, bits, string(raw))
		})
	}
}

func checkWireRoles(t *testing.T, arch string, bits int, frozen string) {
	for _, tc := range []struct {
		fixture, name   string
		version         int
		want            capabilities
		inputs, results []role
	}{
		{"m11_composition", "Count", 1, valueIR, []role{readSlice}, []role{valueRole}},
		{"m11_composition", "Zero", 1, valueIR | sliceWriter, []role{writeSlice, valueRole}, []role{writeSlice}},
		{"m31_records", "Meter.Read", 1, valueIR | receiverReader, []role{readReceiver}, []role{valueRole}},
		{"m12_conditional_mutation", "Counter.IncIf", 2, branchStores | receiverWriter, []role{writeReceiver, valueRole}, []role{valueRole, writeReceiver}},
		{"m13_control_flow", "Countdown", 3, explicitFuel | loopControl, []role{valueRole, valueRole}, []role{valueRole}},
		{"m30_mutable", "Bump", 3, explicitFuel | loopControl | sliceWriter, []role{writeSlice, valueRole}, []role{writeSlice}},
		{"m16_memory", "Meta.Copy", 4, pairSnapshots, []role{objectIdentity, objectIdentity, objectSnapshot, objectSnapshot}, []role{objectSnapshot, objectSnapshot}},
		{"m17_storage", "Shift", 5, backingStorage, []role{storageBorrow}, []role{storageResult}},
		{"m17_storage", "Pgids.Merge", 5, backingStorage | loopControl, []role{storageBorrow, storageBorrow}, []role{storageResult}},
		{"m18_maps", "Increment", 6, pairSnapshots | mapSnapshots, []role{mapIdentity, mapIdentity, mapSnapshot, mapSnapshot, valueRole}, []role{mapSnapshot, mapSnapshot}},
		{"m22_unwind", "Recover", 10, unwindOutcome, []role{unwindCell, valueRole, valueRole}, []role{panicTag, panicPayload, valueRole, unwindCell}},
		{"m30_mutable", "Advance", 30, explicitFuel | loopControl | pairSnapshots, []role{objectIdentity, objectIdentity, objectSnapshot, objectSnapshot, valueRole}, []role{objectSnapshot, objectSnapshot}},
		{"m30_mutable", "Cycle", 31, explicitFuel | loopControl | pairSnapshots | mapSnapshots, []role{mapIdentity, mapIdentity, mapSnapshot, mapSnapshot, valueRole}, []role{mapSnapshot, mapSnapshot}},
		{"m36_pointers", "Select", 36, tripleSnapshots, []role{objectIdentity, objectIdentity, objectIdentity, objectSnapshot, objectSnapshot, objectSnapshot, valueRole, valueRole}, []role{valueRole, objectSnapshot, objectSnapshot, objectSnapshot}},
		{"m43_range", "Sum", 43, valueIR | mapOrderWitness, []role{valueRole, valueRole, orderWitness}, []role{valueRole}},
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
			digest := fmt.Sprintf("%x  linux/%s/%s\n", sha256.Sum256(data), arch, tc.name)
			if !strings.Contains(frozen, digest) {
				t.Fatalf("changed frozen IR: %s", digest)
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
			if q.Bits != bits || len(q.Inputs) != len(tc.inputs) || len(q.Results) != len(tc.results) {
				t.Fatalf("unexpected boundary %d %v -> %v", q.Bits, q.Inputs, q.Results)
			}
			sig := q.signature()
			for i, want := range tc.inputs {
				b := sig.input(i)
				if b.role != want || b.id != q.Inputs[i] || (want == objectIdentity || want == mapIdentity) && (!b.targetSized || b.signed || b.width != bits) {
					t.Fatalf("input %d: %+v, want role %d", i, b, want)
				}
			}
			for i, want := range tc.results {
				b := sig.result(i)
				if b.role != want || b.id != q.Results[i] {
					t.Fatalf("result %d: %+v, want role %d", i, b, want)
				}
				if i >= sig.end && q.Step != nil && b != sig.slot(len(q.Slots)-len(q.Results)+i) {
					t.Fatalf("loop lost snapshot role %d", i)
				}
			}
			if q.HasStorage() {
				for i, id := range q.Slots {
					want := storageBorrow
					if id == owned {
						want = storageOwned
					}
					if b := sig.slot(i); b.role != want || b.id != id {
						t.Fatalf("storage slot %d: %+v", i, b)
					}
				}
			}
			// Compare one observation per layout. The native oracle suites
			// exercise nonzero inputs and check each Lean path independently.
			var zero func(string) Value
			zero = func(id string) (v Value) {
				for _, f := range q.Records[id].Fields {
					v.Fields = append(v.Fields, zero(f.Type))
				}
				return
			}
			args := make([]Value, len(q.Inputs))
			for i, id := range q.Inputs {
				args[i] = zero(id)
			}
			before, err := Execute(p, args)
			if err != nil {
				t.Fatal(err)
			}
			after, err := Execute(&q, args)
			if err != nil || !reflect.DeepEqual(before, after) || !reflect.DeepEqual(summarizeEffects(p), summarizeEffects(&q)) {
				t.Fatalf("changed observation or effects: %+v vs %+v (%v)", before, after, err)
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
		{Version: 2, ReadOnlyReceiver: true}, {Version: 3}, {Version: 4, Writable: true},
		{Version: 5, Recursive: true}, {Version: 6, ReadOnlyReceiver: true},
		{Version: 10, Step: &Node{}}, {Version: 1, Writable: true, WritableReceiver: true},
	} {
		if p.checkCapabilities(true) == nil {
			t.Fatalf("accepted incompatible features %+v", p)
		}
	}
}
