package mbt_test

import (
	"context"
	"errors"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
)

func TestTypedDispatcher(t *testing.T) {
	type Deliver struct {
		ID uint8 `quint:"mid"`
	}
	tr, err := itf.Parse([]byte(`{"states":[
		{"mbt::nondetPicks":{"mid":{"tag":"Some","value":3},"node":{"tag":"None","value":{"#tup":[]}}}},
		{"mbt::nondetPicks":{"mid":3,"extra":4}},
		{"mbt::nondetPicks":{"mid":256}},
		{}
	]}`))
	if err != nil {
		t.Fatal(err)
	}
	seen := 0
	failure := errors.New("handler failed")
	deliver := mbt.Bind("deliver", func(ctx context.Context, a Deliver) error {
		if ctx != t.Context() || a.ID != 3 {
			t.Fatal(ctx, a)
		}
		seen++
		return nil
	})
	d := mbt.Actions(deliver, mbt.Bind("drop", func(context.Context, struct{}) error { return failure }))
	if err := d.Step(t.Context(), "deliver", tr.States[0].Picks); err != nil {
		t.Fatal(err)
	}
	if err := d.Step(t.Context(), "drop", itf.Picks{}); !errors.Is(err, failure) {
		t.Fatal(err)
	}
	for i, want := range []string{"unexpected", "overflow", "missing"} {
		err := d.Step(t.Context(), "deliver", tr.States[i+1].Picks)
		if err == nil || !strings.Contains(err.Error(), want) || !strings.Contains(err.Error(), "deliver") {
			t.Errorf("unexpected diagnostic %v", err)
		}
	}
	if err := d.Step(t.Context(), "unknown", itf.Picks{}); err == nil {
		t.Error("accepted unknown action")
	}
	for _, invalid := range []mbt.Dispatcher{
		{}, mbt.Actions(deliver, deliver), mbt.Actions(deliver, mbt.Bind[struct{}]("oops", nil)),
	} {
		if err := invalid.Step(t.Context(), "deliver", tr.States[0].Picks); err == nil {
			t.Error("accepted invalid dispatcher")
		}
	}
	if seen != 1 {
		t.Fatalf("handler called %d times", seen)
	}
}
