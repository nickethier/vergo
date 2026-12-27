package main

import (
	"os"
	"strings"
	"testing"
)

// Each of these rules is false for some input. The models of tables, copied
// maps and sorted keys must not let Lean prove one.
const falseTableRules = `
func RuleFalseSettingKept(a, b map[string]string, name string) bool {
	return Override(a, b)[name] == a[name]
}

func RuleFalseThemeFixed(user map[string]string) bool { return Preferences(user)["theme"] == "light" }

func RuleFalseSettingStays(settings map[string]string, name, other string) bool {
	return WithoutSetting(settings, name)[other] == settings[other]
}

func RuleFalseStockNamesReversed(stock map[string]int, i, j int) bool {
	names := StockNames(stock)
	return i < 0 || j <= i || j >= len(names) || names[i] > names[j]
}

func RuleFalseTariffSame(from, to string) bool {
	there, _ := Tariff(from, to)
	back, _ := Tariff(to, from)
	return there == back
}

func RuleFalseRefunds(d Duty) bool { return MayDo(d, "refund") == MayDo(d, "sell") }
`

// The benchmark service has rules about its desk. One of them is false, and the
// ones about a sheet of a list need facts about products that Vergo doesn't have.
func TestTableRules(t *testing.T) {
	source, err := os.ReadFile("../../testdata/rules/shop/desk.go")
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile("../../testdata/rules/shop/desk_test.go")
	if err != nil {
		t.Fatal(err)
	}
	tests, _, found := strings.Cut(string(data), "func RuleSheetSize")
	if !found {
		t.Fatal("no rules about a sheet")
	}
	proveRules(t, string(source), strings.Replace(tests, "RuleClerkCloses", "RuleFalseClerkCloses", 1)+falseTableRules, 22)
}
