package core_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/testutil"
)

const slicesBridgeModule = "example.org/vergo/slicesbridge"

// runSliceBridge copies the installed stdlib slices package into a temporary
// module alongside bridgeSource and runs runnerSource against it without using
// a GOROOT -overlay.
func runSliceBridge(t *testing.T, osName, arch, helper, bridgeSource, runnerSource string, stdin []byte) []byte {
	t.Helper()
	dir := t.TempDir()
	slicesDst := filepath.Join(dir, "slices")
	if err := os.MkdirAll(slicesDst, 0700); err != nil {
		t.Fatal(err)
	}
	slicesSrc := filepath.Join(runtime.GOROOT(), "src", "slices")
	entries, err := os.ReadDir(slicesSrc)
	if err != nil {
		t.Fatalf("read stdlib slices dir: %v", err)
	}
	for _, entry := range entries {
		name := entry.Name()
		if entry.IsDir() || !strings.HasSuffix(name, ".go") || strings.HasSuffix(name, "_test.go") {
			continue
		}
		data, err := os.ReadFile(filepath.Join(slicesSrc, name))
		if err != nil {
			t.Fatalf("read stdlib slices/%s: %v", name, err)
		}
		if err := os.WriteFile(filepath.Join(slicesDst, name), data, 0600); err != nil {
			t.Fatal(err)
		}
	}
	if err := os.WriteFile(filepath.Join(dir, "go.mod"), []byte(testutil.GoMod(slicesBridgeModule)), 0600); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(filepath.Join(slicesDst, "vergo_test_bridge.go"), []byte(bridgeSource), 0600); err != nil {
		t.Fatal(err)
	}
	rewritten := strings.ReplaceAll(runnerSource, `"slices"`, `"`+slicesBridgeModule+`/slices"`)
	if err := os.WriteFile(filepath.Join(dir, "main.go"), []byte(rewritten), 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), "GOARCH="+arch, "GOOS="+osName, "GOWORK=off")
	if stdin != nil {
		cmd.Stdin = bytes.NewReader(stdin)
	}
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native %s helper: %v\n%s", helper, err, raw)
	}
	return raw
}

// Run one batch against an unexported helper in the host standard library.
func replayNativeSliceHelper[Result, Input any](t *testing.T, helper, bridgeSource, runnerSource string, cases []Input) []Result {
	t.Helper()
	return replayNativeSliceHelperOn[Result](t, runtime.GOOS, runtime.GOARCH, helper, bridgeSource, runnerSource, cases)
}

func replayNativeSliceHelperOn[Result, Input any](t *testing.T, osName, arch, helper, bridgeSource, runnerSource string, cases []Input) []Result {
	t.Helper()
	input, err := json.Marshal(cases)
	if err != nil {
		t.Fatal(err)
	}
	raw := runSliceBridge(t, osName, arch, helper, bridgeSource, runnerSource, input)
	var results []Result
	if err := json.Unmarshal(raw, &results); err != nil || len(results) != len(cases) {
		t.Fatalf("native %s results: got %d rows, want %d: %v", helper, len(results), len(cases), err)
	}
	return results
}
