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
	g := integrationGoint(t)
	for _, c := range []struct{ property, step, status string }{{"healthy", "", "no_violation"}, {"faulty", "mutant", "refuted"}} {
		got, err := g.VerifyTemporal(ctx, r, TemporalOpts{Spec: "testdata/scheduler.qnt", Temporal: c.property, Step: c.step})
		if err != nil || got.Status != c.status || got.DistinctStates != 4 || got.SpecSHA256 == "" || got.GointVersion != GointVersion || got.QuintVersion == "" || got.Formula != "implies(weakFair("+got.Step+", Tup(done, turn)), eventually(done))" {
			t.Fatalf("%v: %+v", err, got)
		}
		if c.step == "" && (got.LoopTo != nil || got.Witness != "" || len(got.Warnings) != 0) {
			t.Fatalf("unexpected details: %+v", got)
		}
		if c.step == "mutant" && (got.LoopTo == nil || *got.LoopTo != 0 || !strings.Contains(got.Witness, "goes back to state 0, and so on forever\n  > pass")) {
			t.Fatalf("unexpected cycle: %s", got.Witness)
		}
	}
}

// The integration tests cover the real output.
const (
	temporalPass = "[ok] No violation found (4 states, up to 3 steps, 500µs)\nChecked temporal properties: healthy\n"
	temporalFail = "State 0\n  x = 0\n\nThen it stays in state 0 forever\n\n[violation] healthy: false for this behavior\n\nFound a violation (4 states, up to 3 steps, 500µs)\n"
	temporalLoop = `{"loop":1,"states":[{},{}]}`
)

func TestTemporalVerdicts(t *testing.T) {
	warned := temporalPass + "[warning] healthy assumes a fairness that is not possible any more after some state.\n\nState 0\n  x = 0\n"
	for _, tc := range []struct {
		name, stdout, trace, exit, status string
		loop                              int
	}{
		{"pass", temporalPass, "", "0", "no_violation", -1},
		{"warning", warned, "", "0", "no_violation", -1},
		{"cycle", temporalFail, temporalLoop, "1", "refuted", 1},
		{"partial", "[incomplete] The search stopped at --max-states=3 (4 states, up to 3 steps, 1s)\nChecked temporal properties: healthy\n", "", "3", "incomplete", -1},
		{"unfinished", "[incomplete] The search stopped at --max-memory=4 (4 states, up to 3 steps, 1s)\nNo answer for these temporal properties, since the search stopped at --max-memory=4: healthy\n", "", "3", "incomplete", -1},
		{"not checked", strings.Replace(temporalPass, "Checked temporal", "No answer for these temporal", 1), "", "0", "incomplete", -1},
		{"other property", strings.Replace(temporalPass, "healthy", "other", 1), "", "0", "incomplete", -1},
		{"other violation", strings.Replace(temporalFail, "healthy", "other", 1), temporalLoop, "1", "incomplete", -1},
		{"vacuous", strings.Replace(temporalPass, "4 states", "0 states", 1), "", "0", "incomplete", -1},
		{"failed process", temporalPass, "", "1", "incomplete", -1},
		{"inconsistent", temporalFail, temporalLoop, "0", "incomplete", -1},
		{"two runs", temporalPass + temporalPass, "", "0", "incomplete", -1},
		{"no trace", temporalFail, "", "1", "incomplete", -1},
		{"no loop", temporalFail, `{"states":[{},{}]}`, "1", "incomplete", -1},
		{"invalid loop", temporalFail, `{"loop":2,"states":[{},{}]}`, "1", "incomplete", -1},
		{"invalid trace", temporalFail, `{`, "1", "incomplete", -1},
	} {
		t.Run(tc.name, func(t *testing.T) {
			res := TemporalResult{TemporalOpts: TemporalOpts{Temporal: "healthy"}, Status: "incomplete"}
			out, err := fakeGoint(t, tc.stdout, tc.trace, tc.exit).verify(t.Context(), "m.qnt", "violation")
			if err == nil {
				err = res.read(out)
			}
			loop := -1
			if res.LoopTo != nil {
				loop = *res.LoopTo
			}
			if (err != nil) != (tc.status == "incomplete") || res.Status != tc.status || loop != tc.loop || (len(res.Warnings) == 1) != (tc.name == "warning") {
				t.Fatalf("%+v: %v", res, err)
			}
			if tc.loop >= 0 && !strings.HasSuffix(res.Witness, "in state 0 forever") {
				t.Errorf("witness %q", res.Witness)
			}
		})
	}
}

const temporalCompilation = `{"stage":"compiling","main":"scheduler","errors":[],"modules":[{"name":"scheduler","declarations":[
{"kind":"def","name":"healthy","qualifier":"temporal","expr":{"kind":"app","opcode":"eventually","args":[{"kind":"name","name":"done"}]}},
{"kind":"def","name":"q::init","qualifier":"action","expr":{"kind":"name","name":"init"}},
{"kind":"def","name":"q::step","qualifier":"action","expr":{"kind":"name","name":"step"}},
{"kind":"def","name":"q::temporalProps","qualifier":"temporal","expr":{"kind":"app","opcode":"and","args":[{"kind":"name","name":"healthy"}]}}
]}]}`

func TestTemporalSelectors(t *testing.T) {
	opts := TemporalOpts{Main: "scheduler", Init: "init", Step: "step", Temporal: "healthy"}
	for _, s := range []string{
		"Do you want to proceed?",
		strings.Replace(temporalCompilation, "healthy", "faulty", 1),
		strings.ReplaceAll(temporalCompilation, "scheduler", "other"),
		strings.Replace(temporalCompilation, `"step"`, `"mutant"`, 1),
		strings.Replace(temporalCompilation, `"temporal"`, `"val"`, 1),
		strings.Replace(temporalCompilation, `"and"`, `"not"`, 1),
		strings.Replace(temporalCompilation, `"healthy"}]`, `"healthy"},{"kind":"name","name":"faulty"}]`, 1),
		strings.Replace(temporalCompilation, `"errors":[]`, `"errors":["unsupported"]`, 1),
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
	scratch := t.TempDir()
	t.Setenv("TMPDIR", scratch)
	spec := writeFile(t, filepath.Join(dir, "scheduler.qnt"), strings.Replace(string(model), "temporal healthy", extra.String()+"temporal healthy", 1), 0600)
	compiled, diagnostics, err := r.compileTemporal(ctx, "--main=scheduler", "--init=init", "--step=step", "--temporal=healthy", spec)
	if files, err := filepath.Glob(filepath.Join(scratch, "vergo-selectors-*.json")); err != nil || len(files) != 0 {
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
`+temporalCompilation+`
IR
  case "$MODE" in
   compile-overflow) head -c 2100000 /dev/zero | tr '\000' ' ' ;;
   compile-stderr) head -c 2100000 /dev/zero >&2 ;;
  esac
  exit 0
fi
exit 7
`, 0700)
	goint := writeFile(t, filepath.Join(dir, "goint"), `#!/bin/sh
if [ "$1" = "--version" ]; then echo goint 0.4.0; exit 0; fi
case "$*" in
 "verify --main=scheduler --init=init --step=step --temporal=healthy --no-invariant --out-itf="*" -- scheduler.qnt") ;;
 *) exit 7;;
esac
case "$MODE" in
 slow) exec sleep 20 ;;
 drift) echo "// changed" >> "$MODEL";;
 large) head -c 20000000 /dev/zero ;;
esac
cat <<'LOG'
`+temporalPass+`LOG
`, 0700)
	g := Goint{goint}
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
			res, err := g.VerifyTemporal(ctx, &r, opts)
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
		if res, err := g.VerifyTemporal(t.Context(), &r, opts); err == nil || res.Status != "incomplete" {
			t.Fatalf("accepted %q", name)
		}
	}
}
