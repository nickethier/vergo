package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/mod/modfile"
)

func TestTestOutputKeepsTheRace(t *testing.T) {
	harness := strings.Repeat("  "+library+"/mbt.replay()\n      replay.go:1 +0x1\n  testing.tRunner()\n      testing.go:1 +0x1\n", 30)
	out := testOutput("ok so far\n==================\nWARNING: DATA RACE\nRead at 0x1 by goroutine 21:\n  shop.(*S).Inc.func1()\n      shop.go:5 +0x30\n" + harness +
		"\nPrevious write at 0x1 by goroutine 20:\n  shop.(*driver).Reset()\n      shop_test.go:28 +0x64\n" + harness)
	for _, want := range []string{"WARNING: DATA RACE", "Read at", "shop.go:5", "Previous write at", "shop_test.go:28", "sync.Mutex"} {
		if !strings.Contains(out, want) {
			t.Errorf("no %q in\n%s", want, out)
		}
	}
	if strings.Contains(out, "replay.go") || strings.Contains(out, "tRunner") {
		t.Errorf("calls of the test library in\n%s", out)
	}
	if got := testOutput("short\n"); got != "short" {
		t.Errorf("got %q", got)
	}
}

func TestLibraryGo(t *testing.T) {
	data, err := os.ReadFile("../../pkg/go.mod")
	if err != nil {
		t.Fatal(err)
	}
	mod, err := modfile.Parse("go.mod", data, nil)
	if err != nil {
		t.Fatal(err)
	}
	if mod.Go.Version != libraryGo {
		t.Errorf("pkg/go.mod has go %s, and libraryGo is %s", mod.Go.Version, libraryGo)
	}
	dir := t.TempDir()
	for line, want := range map[string]bool{"go 1.23.0": true, "go 1.24.3": true, "go 1.25": false, "go 1.26": false, "go 1.27.1": false, "": true} {
		if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte("module m\n\n"+line+"\n"), 0o600); err != nil {
			t.Fatal(err)
		}
		if got := raisesGo(dir) != ""; got != want {
			t.Errorf("%q: %v", line, got)
		}
	}
}

// The next command checks what is missing, not again what has just run.
func TestUncheckedModelSaysWhatToRun(t *testing.T) {
	c := verificationCheck{Target: "orders-go", Engine: engineConformance, ErrorCode: "linked_target_unverified", Error: "x",
		Rerun: "vergo verify orders-go", LinkStatuses: map[string]string{"stock-model": "missing", "orders-model": "stale", "other": "fresh"}}
	_, lines := c.failText()
	if got, want := lines[len(lines)-1], "Next: vergo verify orders-model stock-model"; got != want {
		t.Errorf("got %q, want %q", got, want)
	}
}
