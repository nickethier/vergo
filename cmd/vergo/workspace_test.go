package main

import (
	"bytes"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// Many repositories have a go.work file and no go.mod at their root.
func TestWorkspaceRoot(t *testing.T) {
	workspace := t.TempDir()
	writeDiscoveryFixture(t, workspace, map[string]string{
		"go.work":              "go 1.26\n\nuse (\n  ./libs/limit\n  ./app\n)\nreplace example.org/old => ./old\n",
		"libs/limit/go.mod":    "module example.org/limit\n\ngo 1.26\n",
		"libs/limit/l.go":      "package limit\nfunc Cap(x, most uint64) uint64 {\n\tif x > most {\n\t\treturn most\n\t}\n\treturn x\n}\n",
		"libs/limit/l_test.go": "package limit\nfunc RuleCap(x, most uint64) bool { return Cap(x, most) <= most }\n",
		"app/go.mod":           "module example.org/app\n\ngo 1.26\nrequire example.org/old v1.0.0\n",
		"app/a.go":             "package app\nimport (\n\t\"example.org/limit\"\n\t\"example.org/old\"\n)\nfunc Page(n uint64) uint64 { return limit.Cap(n, old.Most) }\n",
		"app/a_test.go":        "package app\nfunc RulePage(n uint64) bool { return Page(n) <= 50 }\n",
		"old/go.mod":           "module example.org/old\n\ngo 1.26\n",
		"old/o.go":             "package old\nconst Most = 50\n",
	})
	t.Setenv("GOWORK", "")
	t.Setenv("GOFLAGS", "")
	for _, tc := range []struct {
		dir, pattern string
		want, not    string
	}{
		{".", "", "RulePage RuleCap", ""},
		{".", "./...", "RulePage RuleCap", ""},
		{".", "./libs/...", "RuleCap", "RulePage"},
		{".", "./app", "RulePage", "RuleCap"},
		{"libs", "./...", "RulePage RuleCap", ""}, // paths start at go.work, as they do at go.mod
		{"app", "./...", "RulePage", "RuleCap"},
	} {
		t.Chdir(filepath.Join(workspace, tc.dir))
		for _, cmd := range []string{"rules", "try"} {
			args := []string{cmd}
			if tc.pattern != "" {
				args = append(args, tc.pattern)
			}
			var out bytes.Buffer
			if err := run(args, &out); err != nil {
				t.Fatalf("%v in %s: %v\n%s", args, tc.dir, err, &out)
			}
			for name := range strings.FieldsSeq(tc.want) {
				if !strings.Contains(out.String(), name) {
					t.Errorf("%v in %s lacks %s:\n%s", args, tc.dir, name, &out)
				}
			}
			if tc.not != "" && strings.Contains(out.String(), tc.not) {
				t.Errorf("%v in %s has %s:\n%s", args, tc.dir, tc.not, &out)
			}
		}
	}

	t.Chdir(workspace)
	var out bytes.Buffer
	if err := run([]string{"scan"}, &out); err != nil || !strings.Contains(out.String(), "can model 2 of 2 functions in 2 packages") {
		t.Errorf("scan: %v\n%s", err, &out)
	}
	out.Reset()
	if err := run([]string{"doctor"}, &out); !strings.Contains(out.String(), "none here, the workspace has app, libs/limit") {
		t.Errorf("doctor: %v\n%s", err, &out)
	}
	for _, args := range [][]string{{"init"}, {"verify"}} {
		if err := run(args, &out); err == nil || !strings.Contains(err.Error(), "run it inside one of its modules: app, libs/limit") {
			t.Errorf("%v: %v", args, err)
		}
	}
	if _, err := os.Stat("go.work.sum"); !os.IsNotExist(err) {
		t.Errorf("go.work.sum: %v", err)
	}
}
