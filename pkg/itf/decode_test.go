package itf

import (
	"math"
	"math/big"
	"reflect"
	"strings"
	"testing"
)

func TestDecodePicks(t *testing.T) {
	type nodeID uint64
	type node struct {
		ID    nodeID
		Owner string
	}
	type request struct {
		Source   node `quint:"from"`
		Range    [2]int16
		Peers    []node `quint:"peers,set"`
		Flags    []bool
		Weights  map[int]int
		Balances map[string]big.Int
		Call     Variant
		Max      *big.Int
	}
	tr, err := Parse([]byte(`{"states":[{"mbt::nondetPicks":{
		"from":{"tag":"Some","value":{"id":{"#bigint":"18446744073709551615"},"owner":"a"}},
		"inactive":{"tag":"None","value":{"#tup":[]}},
		"range":{"#tup":[-32768,32767]},
		"peers":{"#set":[{"id":1,"owner":"x"}]},
		"flags":[false,true],
		"weights":{"#map":[[1,-7]]},
		"balances":{"#map":[["x",9]]},
		"call":{"tag":"Send","value":{"#tup":["peer",32]}},
		"max":{"#bigint":"18446744073709551616"}
	}}]}`))
	if err != nil {
		t.Fatal(err)
	}
	picks := tr.States[0].Picks
	r, err := DecodePicks[request](picks)
	if err != nil {
		t.Fatal(err)
	}
	if r.Source != (node{math.MaxUint64, "a"}) || r.Range != [2]int16{-32768, 32767} ||
		!reflect.DeepEqual(r.Peers, []node{{1, "x"}}) || !reflect.DeepEqual(r.Flags, []bool{false, true}) ||
		r.Weights[1] != -7 || !reflect.DeepEqual(r.Balances["x"], *big.NewInt(9)) ||
		r.Call.Tag != "Send" || r.Max.BitLen() != 65 {
		t.Fatalf("wrong values: %#v", r)
	}
	payload, err := Decode[Tuple](r.Call.Value)
	if err != nil || !reflect.DeepEqual(payload.Elements, []any{"peer", big.NewInt(32)}) {
		t.Fatalf("variant payload: %v, %v", payload, err)
	}
	before := tr.ExecutionSHA256()
	r.Max.SetInt64(1)
	r.Call.Value.(Tuple).Elements[1].(*big.Int).SetInt64(2)
	if before != tr.ExecutionSHA256() {
		t.Fatal("decoded picks alias original")
	}
}

func TestDecodeRejectsMismatchedTypes(t *testing.T) {
	type nested struct {
		Row struct{ N uint8 }
	}
	for name, probe := range map[string]func() error{
		"not a record": func() error { _, err := DecodePicks[int](Picks{}); return err },
		"missing":      func() error { _, err := DecodePicks[nested](Picks{}); return err },
		"duplicate": func() error {
			type pair struct {
				ID   int
				Also int `quint:"id"`
			}
			_, err := DecodePicks[pair](newPicks(map[string]any{"id": big.NewInt(3)}))
			return err
		},
		"extra":               func() error { _, err := Decode[struct{}](map[string]any{"extra": true}); return err },
		"signed":              func() error { _, err := Decode[int8](big.NewInt(128)); return err },
		"negative":            func() error { _, err := Decode[uint64](big.NewInt(-1)); return err },
		"too large":           func() error { _, err := Decode[uint64](new(big.Int).Lsh(big.NewInt(1), 64)); return err },
		"float":               func() error { _, err := Decode[float64](big.NewInt(1)); return err },
		"set instead of list": func() error { _, err := Decode[[]int](Set{}); return err },
		"list instead of set": func() error {
			_, err := Decode[struct {
				IDs []int `quint:"ids,set"`
			}](map[string]any{"ids": []any{}})
			return err
		},
		"tuple arity": func() error { _, err := Decode[[2]int](Tuple{}); return err },
		"map key":     func() error { _, err := Decode[map[bool]int](map[string]any{"x": big.NewInt(1)}); return err },
		"variant":     func() error { _, err := Decode[Variant](map[string]any{}); return err },
	} {
		if probe() == nil {
			t.Errorf("accepted %s", name)
		}
	}
	_, err := DecodePicks[nested](newPicks(map[string]any{"row": map[string]any{"n": big.NewInt(256)}}))
	if err == nil || !strings.Contains(err.Error(), "picks.row.n") {
		t.Fatal(err)
	}
}

func TestSetDiffOnlyShowsChangedElements(t *testing.T) {
	want := map[string]any{"pending": Set{[]any{"a", "b", "same"}}}
	got := map[string]any{"pending": Set{[]any{"a", "a", "c", "same"}}}
	diffs, err := DiffState(want, got, nil)
	expected := []FieldDiff{
		{"pending", "unexpected", "", `"a"`},
		{"pending", "missing", `"b"`, ""},
		{"pending", "unexpected", "", `"c"`},
	}
	if err != nil || !reflect.DeepEqual(diffs, expected) {
		t.Fatalf("diffs: %v, %v", diffs, err)
	}
}
