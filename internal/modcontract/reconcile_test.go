package modcontract

import (
	"github.com/nickethier/vergo/internal/core"
	"testing"
)

func TestReconcileQuota(t *testing.T) {
	const quota = "github.com/nickethier/vergo/internal/modcontract/testdata/quota"
	src, err := Load(t.Context(), ".", Selection{Patterns: []string{"./testdata/quota", "./testdata/client", "./testdata/mutants"}})
	if err != nil {
		t.Fatal(err)
	}
	targets := []Target{{Package: quota, Name: "Remaining"}, {Package: quota, Name: "Left"}}
	inv, err := DiscoverCalls(src, targets)
	if err != nil {
		t.Fatal(err)
	}
	var roots []*core.Program
	for path, names := range map[string][]string{"quota": {"CanAllocate", "Allocate", "Left"}, "client": {"Available", "Guarded"}, "mutants": {"Swapped", "Reversed", "Discard"}} {
		ps, err := core.LoadRoots(".", "./testdata/"+path, names)
		if err != nil {
			t.Fatal(err)
		}
		roots = append(roots, ps...)
	}
	sites, err := Reconcile(src, targets, inv, roots)
	if err != nil {
		t.Fatal(err)
	}
	if len(sites) != 10 {
		t.Fatalf("expected nine direct and one transitive occurrence, got %v", sites)
	}
	bad := inv
	bad.Sites = bad.Sites[1:]
	if _, err := Reconcile(src, targets, bad, roots); err == nil {
		t.Fatal("accepted dropped site")
	}
	bad = inv
	bad.Scope.Tests = true
	if _, err := Reconcile(src, targets, bad, roots); err == nil {
		t.Fatal("accepted changed scope")
	}
	if _, err := Reconcile(src, targets, inv, roots[1:]); err == nil {
		t.Fatal("accepted missing caller")
	}
}
