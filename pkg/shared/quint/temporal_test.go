package quint

import (
	"context"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

func TestTemporalScheduler(t *testing.T) {
	r, ctx := integrationRunner(t)
	for _, c := range []struct{ property, step, status string }{{"healthy", "", "no_violation"}, {"faulty", "mutant", "refuted"}} {
		got, err := r.VerifyTemporal(ctx, TemporalOpts{Spec: "testdata/scheduler.qnt", Temporal: c.property, Step: c.step})
		if err != nil || got.Status != c.status || got.DistinctStates != 4 || got.SpecSHA256 == "" || got.TLCVersion == "" || got.QuintVersion == "" || got.Formula != "implies(weakFair("+got.Step+", Tup(done, turn)), eventually(done))" {
			t.Fatalf("%v: %+v", err, got)
		}
		if c.step == "mutant" && (got.LoopTo != 1 || !strings.Contains(got.Witness, "Back to state 1: <pass")) {
			t.Fatalf("unexpected cycle: %s", got.Witness)
		}
	}
}

// Reduced transcripts retain only the markers that the experimental parser
// depends on. The separate integration test covers the actual CLI formatting.
const tlcStart = `[TLC] Running TLC model checker...
TLC2 Version 123
Semantic processing of module scheduler
Implied-temporal checking--satisfiability problem has 1 branches.
Checking temporal properties for the complete state space with 4 total distinct states at (now)
`
const tlcEnd = `7 states generated, 4 distinct states found, 0 states left on queue.
The depth of the complete state graph search is 3.
Finished in 01s at (now)
`
const tlcPass = tlcStart + finishedTemporal + "01s at now\n" + completed + "\n" + tlcEnd + "[ok] No violation found (123ms)."
const tlcFail = tlcStart + violated + "\n" + behavior + `
State 1: <Initial predicate>
x = 0

State 2: <pass>
x = 1

Back to state 1: <pass>
` + finishedTemporal + "01s at now\n" + tlcEnd + "[violation] Found an issue (123ms)."

func TestTemporalVerdicts(t *testing.T) {
	for _, tc := range []struct {
		name, stdout, stderr string
		code                 int
		status               string
		loop                 int
	}{
		{"pass", tlcPass, "", 0, "no_violation", 0},
		{"cycle", tlcFail, "error: found a counterexample", 1, "refuted", 1},
		{"stutter", strings.Replace(tlcFail, "Back to state 1: <pass>", "State 3: Stuttering", 1), "", 1, "refuted", 2},
		{"prompt", tlcPass, "Do you want to proceed with Apalache anyway? (y/N)", 0, "incomplete", 0},
		{"error", tlcPass, "error: handling fairness is not supported", 0, "incomplete", 0},
		{"no branches", strings.Replace(tlcPass, "1 branches", "0 branches", 1), "", 0, "incomplete", 0},
		{"invalid depth", strings.Replace(tlcPass, "search is 3.", "search is unknown.", 1), "", 0, "incomplete", 0},
		{"missing temporal check", strings.Replace(tlcPass, "complete state space", "partial state space", 1), "", 0, "incomplete", 0},
		{"wrong module", strings.Replace(tlcPass, "scheduler", "other", 1), "", 0, "incomplete", 0},
		{"vacuous", strings.ReplaceAll(tlcPass, "4 ", "0 "), "", 0, "incomplete", 0},
		{"bad counts", strings.Replace(tlcPass, "4 total", "1 total", 1), "", 0, "incomplete", 0},
		{"partial", strings.Replace(tlcPass, "0 states left", "3 states left", 1), "", 0, "incomplete", 0},
		{"conflicting queue", strings.Replace(tlcPass, tlcEnd, "7 states generated, 4 distinct states found, 3 states left on queue.\n"+tlcEnd, 1), "", 0, "incomplete", 0},
		{"truncation", strings.TrimSuffix(tlcPass, "."), "", 0, "incomplete", 0},
		{"inconsistent", tlcFail, "", 0, "incomplete", 0},
		{"failed process", tlcPass, "", 1, "incomplete", 0},
		{"conflicting violation on stderr", tlcPass, "[violation] Found an issue (1ms).", 0, "incomplete", 0},
		{"conflicting success on stderr", tlcFail, "[ok] No violation found (1ms).", 1, "incomplete", 0},
		{"duplicate early completion", completed + "\n" + tlcPass, "", 0, "incomplete", 0},
		{"misordered completion", completed + "\n" + strings.Replace(tlcPass, completed, "", 1), "", 0, "incomplete", 0},
		{"two runs", tlcPass + "\n" + tlcPass, "", 0, "incomplete", 0},
		{"invalid loop", strings.Replace(tlcFail, "Back to state 1", "Back to state 3", 1), "", 1, "incomplete", 0},
		{"gapped witness", strings.Replace(tlcFail, "State 2", "State 4", 1), "", 1, "incomplete", 0},
		{"hidden loop", strings.Replace(tlcFail, "x = 1", "x = 1\nBack to state 2: <pass>", 1), "", 1, "incomplete", 0},
		{"hidden state", strings.Replace(tlcFail, "x = 1", "x = 1\n  State 3: Stuttering", 1), "", 1, "incomplete", 0},
		{"second initial", strings.Replace(tlcFail, "State 2: <pass>", "State 2: <Initial predicate>", 1), "", 1, "incomplete", 0},
		{"missing loop", strings.Replace(tlcFail, "Back to state 1: <pass>", "", 1), "", 1, "incomplete", 0},
		{"other violation", strings.Replace(tlcFail, "q_temporalProps", "unknown", 1), "", 1, "incomplete", 0},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res := TemporalResult{TemporalOpts: TemporalOpts{Main: "scheduler"}, Status: "incomplete"}
			err := res.readTLC(tc.stdout, tc.stderr, tc.code)
			if (err != nil) != (tc.status == "incomplete") || res.Status != tc.status || res.LoopTo != tc.loop {
				t.Fatalf("%+v: %v", res, err)
			}
		})
	}
}

const tlcCompilation = `{"stage":"compiling","main":"scheduler","errors":[],"modules":[{"name":"scheduler","declarations":[
{"kind":"def","name":"healthy","qualifier":"temporal","expr":{"kind":"app","opcode":"eventually","args":[{"kind":"name","name":"done"}]}},
{"kind":"def","name":"q::init","qualifier":"action","expr":{"kind":"name","name":"init"}},
{"kind":"def","name":"q::step","qualifier":"action","expr":{"kind":"name","name":"step"}},
{"kind":"def","name":"q::temporalProps","qualifier":"temporal","expr":{"kind":"app","opcode":"and","args":[{"kind":"name","name":"healthy"}]}}
]}]}`

func TestTemporalSelectors(t *testing.T) {
	opts := TemporalOpts{Main: "scheduler", Init: "init", Step: "step", Temporal: "healthy"}
	for _, s := range []string{
		"Do you want to proceed?",
		strings.Replace(tlcCompilation, "healthy", "faulty", 1),
		strings.ReplaceAll(tlcCompilation, "scheduler", "other"),
		strings.Replace(tlcCompilation, `"step"`, `"mutant"`, 1),
		strings.Replace(tlcCompilation, `"temporal"`, `"val"`, 1),
		strings.Replace(tlcCompilation, `"and"`, `"not"`, 1),
		strings.Replace(tlcCompilation, `"healthy"}]`, `"healthy"},{"kind":"name","name":"faulty"}]`, 1),
		strings.Replace(tlcCompilation, `"errors":[]`, `"errors":["unsupported"]`, 1),
	} {
		if got, err := opts.compiledFormula(s); err == nil {
			t.Fatalf("accepted %q as %s", s, got)
		}
	}
}

func TestTemporalLargeCompilation(t *testing.T) {
	r, ctx := integrationRunner(t)
	dir := t.TempDir()
	model, err := os.ReadFile("testdata/scheduler.qnt")
	if err != nil {
		t.Fatal(err)
	}
	var extra strings.Builder
	for i := range 100 {
		fmt.Fprintf(&extra, "pure val extra%d = %d + 1\n", i, i)
	}
	spec := writeFile(t, filepath.Join(dir, "scheduler.qnt"), strings.Replace(string(model), "temporal healthy", extra.String()+"temporal healthy", 1), 0600)
	compiled, diagnostics, err := r.temporalCommand(ctx, dir, "compile", "--target=json", "--main=scheduler", "--init=init", "--step=step", "--temporal=healthy", spec)
	if files, err := filepath.Glob(filepath.Join(dir, "selectors-*.json")); err != nil || len(files) != 0 {
		t.Fatalf("temporary compilation files %v: %v", files, err)
	}
	if err != nil || len(compiled) <= 64<<10 {
		t.Fatalf("compiled %d bytes: %v %s", len(compiled), err, diagnostics)
	}
	opts := TemporalOpts{Main: "scheduler", Init: "init", Step: "step", Temporal: "healthy"}
	if got, err := opts.compiledFormula(compiled); err != nil || got != "implies(weakFair(step, Tup(done, turn)), eventually(done))" {
		t.Fatalf("compiled formula %q: %v", got, err)
	}
}

func TestTemporalExecution(t *testing.T) {
	dir := t.TempDir()
	spec := writeFile(t, filepath.Join(dir, "scheduler.qnt"), "module scheduler {}", 0600)
	opts := TemporalOpts{Spec: spec, Temporal: "healthy"}
	bin := writeFile(t, filepath.Join(dir, "quint"), `#!/bin/sh
if [ "$1" = "--version" ]; then echo 0.35.0; exit 0; fi
if [ "$1" = compile ]; then
  [ "$*" = "compile --target=json --main=scheduler --init=init --step=step --temporal=healthy $MODEL" ] || exit 8
  case "$MODE" in
   compile-slow) sleep 20 ;;
   compile-truncated) echo '{"stage":"compiling"'; exit 0 ;;
   compile-large) [ -f /dev/stdout ] || exit 9; head -c 100000 /dev/zero | tr '\000' ' ' ;;
   compile-prompt) echo "Do you want to proceed? (y/n)" >&2 ;;
   compile-error) echo "Error: compilation failed" >&2 ;;
   compile-unsupported) echo "Unsupported fairness" >&2 ;;
  esac
  cat <<'IR'
`+tlcCompilation+`
IR
  case "$MODE" in
   compile-overflow) head -c 2100000 /dev/zero | tr '\000' ' ' ;;
   compile-stderr) head -c 2100000 /dev/zero >&2 ;;
  esac
  exit 0
fi
case "$*" in
 "verify --server-endpoint=localhost:"[1-9]*" --backend=tlc --verbosity=3 --main=scheduler --init=init --step=step --temporal=healthy $MODEL") ;;
 *) exit 7;;
esac
case "$MODE" in
 slow) sleep 20 ;;
 drift) echo "// changed" >> "$MODEL";;
 large) head -c 2100000 /dev/zero ;;
esac
cat <<'LOG'
`+tlcPass+`
LOG
`, 0700)
	r := Runner{Bin: bin}
	t.Setenv("MODEL", spec)
	for _, mode := range []string{
		"ok", "slow", "drift", "large",
		"compile-large", "compile-truncated", "compile-slow", "compile-overflow",
		"compile-stderr", "compile-prompt", "compile-error", "compile-unsupported",
	} {
		t.Run(mode, func(t *testing.T) {
			t.Setenv("MODE", mode)
			ctx, cancel := context.WithTimeout(t.Context(), 3*time.Second)
			defer cancel()
			slow := mode == "slow" || mode == "compile-slow"
			if slow {
				var stop context.CancelFunc
				ctx, stop = context.WithTimeout(ctx, 100*time.Millisecond)
				defer stop()
			}
			res, err := r.VerifyTemporal(ctx, opts)
			if (mode == "compile-overflow" || mode == "compile-stderr") && (err == nil || !strings.Contains(err.Error(), "exceeded diagnostic limit")) {
				t.Fatalf("missing overflow error: %v", err)
			}
			if mode == "ok" || mode == "compile-large" {
				if err != nil || res.Status != "no_violation" {
					t.Fatalf("%s: %v", res.Status, err)
				}
			} else if err == nil || res.Status != "incomplete" || slow && !errors.Is(err, context.DeadlineExceeded) {
				t.Fatalf("%s: %v", res.Status, err)
			}
		})
	}
	for _, name := range []string{"", "a,b", "../main", "healthy or true"} {
		opts.Temporal = name
		if res, err := r.VerifyTemporal(t.Context(), opts); err == nil || res.Status != "incomplete" {
			t.Fatalf("accepted %q", name)
		}
	}
}
