package main

import (
	"encoding/json"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/try"
)

func contractInputs() core.RenderInterface {
	const maxInt = "9223372036854775807"
	text := core.RenderValue{GoType: "string", LeanType: "List Nat", Max: maxInt, Element: &core.RenderValue{GoType: "uint8", LeanType: "Nat", Width: 8}}
	times := core.RenderValue{GoType: "[]time.Time", LeanType: "List T", Max: maxInt, Element: &core.RenderValue{GoType: "time.Time", LeanType: "T", Valid: "Vergo.Time.Valid"}}
	return core.RenderInterface{Adapter: "fuel-step", Binders: []core.RenderBinder{
		{Name: "s", Value: text},
		{Name: "xs", Value: core.RenderValue{GoType: "[]string", LeanType: "List (List Nat)", Max: maxInt, Element: &text}},
		{Name: "ts", Value: times},
		{Name: "fuel", Padding: true},
	}}
}

func TestRuleContractRestrictions(t *testing.T) {
	root := contractInputs()
	joined := core.TextLength{Bytes: 2, Texts: []core.TextInput{{Input: 0}}}
	// Use the same input graph in reverse order to catch mutation between retries.
	for bits := 7; bits >= 0; bits-- {
		want := ruleRestrictions{strings: bits&1 != 0, slices: bits&2 != 0, times: bits&4 != 0}
		built, err := ruleContract(root, want, clockReadings{}, joined)
		if err != nil || built.emitted != want {
			t.Fatalf("%+v: %+v, %v", want, built, err)
		}
		for premise, expected := range map[string]bool{
			"(s.length : Int) ≤ " + longestString:        want.strings,
			"2 + (s.length : Int) ≤ " + longestString:    want.strings,
			"(vergo_x0.length : Int) ≤ " + longestString: want.strings,
			"(xs.length : Int) ≤ " + longestSlice:        want.slices,
			"∀ vergo_a ∈ (ts)":                           want.times,
		} {
			if strings.Contains(built.source, premise) != expected {
				t.Fatalf("%+v: wrong premise %s in %s", want, premise, built.source)
			}
		}
		// Reporting must be independent of the layout of the Lean source.
		built.source = strings.Join(strings.Fields(built.source), " ")
		r := provedRule{Name: "RuleCheck", Status: ruleProved}
		r.recordRestrictions(built.emitted, map[string]string{})
		var assumptions core.RuleAssumptions
		assumptions.Add(r.Name, r.Assumptions, nil)
		text := r.text(try.Result{}) + strings.Join(assumptions.Lines(), "\n")
		data, err := json.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		var report provedRule
		if err := json.Unmarshal(data, &report); err != nil {
			t.Fatal(err)
		}
		for msg, expected := range map[string]bool{shortStringsAssumption: want.strings, shortSlicesAssumption: want.slices, timeOrderAssumption: want.times} {
			if strings.Contains(text, msg) != expected || strings.Contains(strings.Join(report.Assumptions, "\n"), msg) != expected {
				t.Fatalf("%+v: %s / %s", want, text, data)
			}
		}
		if strings.Contains(text, timeOrderWarning) != want.times || (len(report.Warnings) == 1 && report.Warnings[0].Code == "time_order" && report.Warnings[0].Message == timeOrderWarning) != want.times {
			t.Fatalf("warnings for %+v: %s", want, data)
		}
	}
}

func TestRuleContractRefusesMissingPremises(t *testing.T) {
	root := contractInputs()
	root.Binders[0].Value.Max = "2147483647"
	root.Binders = append(root.Binders[:1], root.Binders[3])
	for _, want := range []ruleRestrictions{{strings: true}, {slices: true}, {times: true}} {
		if got, err := ruleContract(root, want, clockReadings{}); err == nil || got != (renderedContract{}) {
			t.Fatalf("%+v: %+v %v", want, got, err)
		}
	}
	root = contractInputs()
	root.Adapter = "direct"
	root.Binders = root.Binders[:3]
	var r provedRule
	var spent time.Duration
	r.proveModel(t.Context(), time.Second, core.Rule{Program: &core.Program{}}, func(string) {}, "", root, ruleRestrictions{strings: true, times: true}, &spent)
	if r.Status != ruleUnproved || len(r.Warnings) != 0 || len(r.Assumptions) != 0 || spent != 0 {
		t.Fatalf("failed attempt leaked restrictions: %+v", r)
	}
}

func TestRuleContractTimeInputs(t *testing.T) {
	root := contractInputs()
	fuel := root.Binders[3]
	at := *root.Binders[2].Value.Element
	root.Binders = []core.RenderBinder{{Name: "a", Value: at}, {Name: "b", Value: at}, fuel}
	want := ruleRestrictions{times: true}
	if _, err := ruleContract(root, want, clockReadings{}); err == nil {
		t.Fatal("accepted time ordering without a triple")
	}
	root.Binders[2] = core.RenderBinder{Name: "c", Value: at}
	root.Binders = append(root.Binders, fuel)
	if got, err := ruleContract(root, want, clockReadings{}); err != nil || !got.emitted.times {
		t.Fatalf("%+v %v", got, err)
	}
}
