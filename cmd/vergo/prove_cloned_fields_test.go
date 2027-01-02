package main

import (
	"encoding/json"
	"os/exec"
	"strings"
	"testing"
)

func TestProveClonedField(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	writeSetupFile(t, "go.mod", "module example.org/store\n\ngo 1.26\n")
	writeSetupFile(t, "store.go", `package store
import "maps"
type table map[string]int
type Store struct{ N int; M table }
func set[M ~map[string]int](m M, k string, v int) { m[k] = v }
func (s Store) Keep() int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M { set(s.M, k, v+1) }
	return s.N
}
func (s Store) Lookup(key string) int {
	s.M = maps.Clone(s.M)
	for k, v := range s.M { set(s.M, k, v+1) }
	return s.M[key]
}
`)
	writeSetupFile(t, "store_test.go", `package store
func RuleKeep(s Store) bool { return s.Keep() == s.N }
func RuleStale(n int) bool {
	s := Store{M: table{"k": n}}
	return s.Lookup("k") == s.M["k"]
}
`)
	var report provedReport
	if err := json.Unmarshal(moduleJSON(t, "rule_broken", "verify", "./..."), &report); err != nil {
		t.Fatal(err)
	}
	want := map[string]string{"RuleKeep": "proved", "RuleStale": "broken"}
	for _, r := range report.Rules {
		if r.Status != want[r.Name] {
			t.Errorf("%s: %+v", r.Name, r)
		}
		if r.Name == "RuleKeep" && !strings.Contains(strings.Join(r.Assumptions, " "), "maps.Clone") {
			t.Error("missing maps.Clone assumption")
		}
		delete(want, r.Name)
	}
	if len(want) != 0 {
		t.Errorf("missing rules: %v", want)
	}
}
