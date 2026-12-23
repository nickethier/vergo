package main

import (
	"bytes"
	"encoding/json"
	"runtime"
	"strings"
	"testing"
)

func TestVersion(t *testing.T) {
	t.Chdir(t.TempDir()) // No go.mod is needed.
	var info map[string]string
	if err := json.Unmarshal(moduleJSON(t, "", "version"), &info); err != nil {
		t.Fatal(err)
	}
	if info["version"] == "" || info["go_version"] != runtime.Version() || info["goos"] != runtime.GOOS || info["goarch"] != runtime.GOARCH {
		t.Fatalf("unexpected version %v", info)
	}
	moduleJSON(t, "invalid_arguments", "version", "extra")
	for _, arg := range []string{"version", "--version"} {
		var b bytes.Buffer
		if err := run([]string{arg}, &b); err != nil || !strings.HasPrefix(b.String(), "vergo "+info["version"]+" (built with go") {
			t.Fatalf("%s: %v %q", arg, err, b.String())
		}
	}
}
