package main

import (
	"encoding/json"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestTemporalIncompleteNoReceipt(t *testing.T) {
	root := t.TempDir()
	t.Chdir(root)
	writeModuleFile(t, root, "go.mod", "module sample.test\n")
	writeModuleFile(t, root, "scheduler.qnt", "module scheduler {}")
	bin := filepath.Join(root, "quint")
	if err := os.WriteFile(bin, []byte(`#!/bin/sh
case "$1" in
--version) echo '0.35.0';;
compile) cat <<'IR'
{"stage":"compiling","main":"scheduler","errors":[],"modules":[{"name":"scheduler","declarations":[
{"kind":"def","name":"progress","qualifier":"temporal","expr":{"kind":"app","opcode":"eventually","args":[{"kind":"name","name":"done"}]}},
{"kind":"def","name":"q::init","qualifier":"action","expr":{"kind":"name","name":"init"}},
{"kind":"def","name":"q::step","qualifier":"action","expr":{"kind":"name","name":"step"}},
{"kind":"def","name":"q::temporalProps","qualifier":"temporal","expr":{"kind":"app","opcode":"and","args":[{"kind":"name","name":"progress"}]}}
]}]}
IR
;;
verify) echo "$TRANSCRIPT";;
*) exit 2;;
esac
`), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("VERGO_QUINT_BIN", bin)
	t.Setenv("VERGO_JAVA_HOME", root)
	for _, transcript := range []string{"Do you want to proceed? (y/N)", "Error: unsupported fairness"} {
		t.Setenv("TRANSCRIPT", transcript)
		var buf strings.Builder
		args := []string{"temporal", "-spec", "scheduler.qnt", "-property", "progress", "-timeout", "10s"}
		if err := run(args, &buf); err == nil || !strings.Contains(buf.String(), "progress = eventually(done)") || !strings.Contains(buf.String(), "incomplete") {
			t.Fatalf("%s: %v", buf.String(), err)
		}
		buf.Reset()
		if err := run(append(args, "--json"), &buf); err == nil {
			t.Fatal("accepted incomplete diagnostic")
		}
		var out struct {
			Status string
			Result temporalReport
		}
		if err := json.Unmarshal([]byte(buf.String()), &out); err != nil || out.Status != "error" || out.Result.Status != "incomplete" || out.Result.Timeout != "10s" || out.Result.Scope != temporalScope || out.Result.Formula != "eventually(done)" || !strings.Contains(out.Result.Output, transcript) {
			t.Fatalf("%s: %v", buf.String(), err)
		}
		if _, err := os.Stat(".vergo"); !os.IsNotExist(err) {
			t.Fatalf("unexpected evidence directory: %v", err)
		}
	}
}
