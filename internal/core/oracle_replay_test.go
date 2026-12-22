package core_test

import (
	"encoding/json"
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// replayModel checks that serialization preserves the generated model.
// Callers run their own native observations against both programs.
func replayModel(t *testing.T, p *core.Program) (*core.Program, string) {
	t.Helper()
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	var restored core.Program
	if err := json.Unmarshal(data, &restored); err != nil {
		t.Fatal(err)
	}
	core.RestoreInputNames(&restored, p)
	model, err := core.Render(&restored, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if original, err := core.Render(p, "auto"); err != nil || original != model {
		t.Fatalf("render changed after JSON replay: %v", err)
	}
	return &restored, model
}

// mutatePositional edits a model rendered with positional input names, so
// the mutation site does not depend on what the Go source calls its inputs.
func mutatePositional(t *testing.T, p *core.Program, before, after string) string {
	t.Helper()
	model, err := core.Render(core.ClearInputNames(p), "auto")
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(model, before) {
		t.Fatalf("missing mutation site %q", before)
	}
	return strings.Replace(model, before, after, 1)
}

func oracleExample(probes *strings.Builder, input, output string) {
	for _, fn := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(probes, "\nexample : %s %s = %s := by decide\n", fn, input, output)
	}
}

// Return false only in the Go-only test tier. Mutation checks can then
// reuse the successfully compiled model without a second tool lookup.
func checkOracleLean(t *testing.T, model, probes string) bool {
	t.Helper()
	if strings.TrimSpace(probes) == "" {
		t.Fatal("no oracle observations")
	}
	if _, err := exec.LookPath("lean"); err != nil {
		return false
	}
	if _, out, err := check.Run(model + probes + pageOracleAudit); err != nil {
		t.Fatalf("%v %.1600s", err, out)
	}
	return true
}

// runNativeFixture inherits the caller's GOOS and GOARCH. A misspelled
// -run selector or a skipped test can otherwise exit successfully.
func runNativeFixture(t *testing.T, dir, name string) []byte {
	t.Helper()
	cmd := exec.Command("go", "test", "-count=1", "-v", "-run", "^"+name+"$", ".")
	cmd.Dir = dir
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native %s in %s: %v\n%s", name, dir, err, raw)
	}
	if !strings.Contains(string(raw), "--- PASS: "+name+" (") {
		t.Fatalf("missing native result for %s in %s:\n%s", name, dir, raw)
	}
	return raw
}
