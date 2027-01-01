package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/pkg/shared/quint"
)

func TestModelUsage(t *testing.T) {
	t.Setenv("VERGO_QUINT_BIN", filepath.Join(t.TempDir(), "missing"))
	for _, tc := range []struct{ args, want string }{
		{"", "vergo model <sim|verify>"},
		{"unknown", "vergo model <sim|verify>"},
		{"sim", "-spec"},
		{"verify", "-spec"},
		{"sim -spec tiny.qnt", "-invariant"},
		{"verify -spec tiny.qnt", "-invariant"},
		{"sim -spec tiny.qnt -invariant good -samples 0", "-samples"},
		{"verify -spec tiny.qnt -invariant good -max-steps -1", "-max-steps"},
		{"sim -spec tiny.qnt -invariant good -observe first,,second", "-observe"},
		{"verify -spec tiny.qnt -invariant good -observe first", "observe"},
		{"sim -spec tiny.qnt -invariant good extra", "extra"},
	} {
		t.Run(tc.args, func(t *testing.T) {
			var out bytes.Buffer
			err := run(append([]string{"model"}, strings.Fields(tc.args)...), &out)
			if err == nil || !strings.Contains(err.Error(), tc.want) || strings.Contains(err.Error(), "VERGO_QUINT_BIN") {
				t.Fatalf("wanted usage error mentioning %q, got %v (output %s)", tc.want, err, &out)
			}
		})
	}
}

const modelTestSpec = `module tiny {
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val good = x >= 0
  val bad = x == 0
  val first = x == 1
  val second = x == 2
}`

func TestModelQuint(t *testing.T) {
	runner, err := quint.Resolve()
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || os.Getenv("VERGO_QUINT_BIN") != "" || !errors.Is(err, exec.ErrNotFound) {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	requireBackend(t, quint.BackendGoint)
	t.Setenv("VERGO_QUINT_BIN", runner.Bin)
	t.Chdir(t.TempDir())
	for _, tc := range []struct {
		name, command, spec, invariant, observe, status, tier string
		wantReached                                           []bool
		wantUnreached                                         []string
	}{
		{"sim", "sim", modelTestSpec, "good", "first,second", "simulated", "simulated", []bool{true, true}, nil},
		{"vacuous", "sim", strings.Replace(modelTestSpec, "x' = x + 1", "x' = x", 1), "good", "first,second", "vacuous_spec", "simulated", []bool{false, false}, []string{"first", "second"}},
		{"no steps", "sim", strings.Replace(modelTestSpec, "x' = x + 1", "all { x < 0, x' = x }", 1), "good", "", "vacuous_spec", "simulated", nil, nil},
		{"sim refutation", "sim", modelTestSpec, "bad", "", "refuted", "simulated", nil, nil},
		{"verify", "verify", modelTestSpec, "good", "", "checked_bounded", "checked_bounded", nil, nil},
		{"verify refutation", "verify", modelTestSpec, "bad", "", "refuted", "checked_bounded", nil, nil},
		{"verify no steps", "verify", strings.Replace(modelTestSpec, "x' = x + 1", "all { x < 0, x' = x }", 1), "good", "", "vacuous_spec", "checked_bounded", nil, nil},
		{"Apalache", "verify -backend apalache", modelTestSpec, "good", "", "checked_bounded", "checked_bounded", nil, nil},
		{"Apalache refutation", "verify -backend apalache", modelTestSpec, "bad", "", "refuted", "checked_bounded", nil, nil},
		{"typecheck failure", "sim", "module tiny { val bad = 1 + true }", "bad", "", "error", "simulated", nil, nil},
	} {
		t.Run(tc.name, func(t *testing.T) {
			const spec = "tiny.qnt"
			command, backend, _ := strings.Cut(tc.command, " ")
			wantBackend := ""
			if command == "verify" {
				wantBackend = "goint 0.4.0"
			}
			if backend != "" {
				requireBackend(t, quint.BackendApalache)
				wantBackend = quint.BackendApalache
			}
			if err := os.WriteFile(spec, []byte(tc.spec), 0o600); err != nil {
				t.Fatal(err)
			}
			args := []string{"model", command, "-spec", spec, "-module", "tiny", "-invariant", tc.invariant, "-max-steps", "3", "--json"}
			args = append(args, strings.Fields(backend)...)
			if command == "sim" {
				args = append(args, "-samples", "2", "-seed", "1")
			}
			if tc.observe != "" {
				args = append(args, "-observe", tc.observe)
			}
			var out bytes.Buffer
			err := run(args, &out)
			var got struct {
				Version                                                               int
				Action, Status, Tier, Engine, Backend, Error, Module, Invariant, Spec string
				SHA                                                                   string `json:"spec_sha256"`
				Domain                                                                map[string]any
				Observations                                                          []struct {
					Name    string
					Reached bool
				}
				Unreached      []string `json:"unreached_observations"`
				TrustBoundary  string   `json:"trust_boundary"`
				Counterexample *quint.Counterexample
			}
			if decodeErr := json.Unmarshal(out.Bytes(), &got); decodeErr != nil {
				t.Fatalf("invalid receipt: %v, output %q, run error %v", decodeErr, &out, err)
			}
			wantFailure := tc.status != tc.tier
			if (err != nil) != wantFailure || (got.Error != "") != wantFailure || got.Status != tc.status || got.Tier != tc.tier {
				t.Fatalf("want %s/%s, got %s (run error: %v)", tc.status, tc.tier, &out, err)
			}
			if got.Version != 1 || got.Action != "model_"+command || !strings.HasPrefix(got.Engine, "quint ") || got.Backend != wantBackend || got.SHA != digest([]byte(tc.spec)) || got.Spec != spec || got.Module != "tiny" || got.Invariant != tc.invariant || !strings.Contains(got.TrustBoundary, "Go conformance") {
				t.Fatalf("incorrect receipt metadata: %s", &out)
			}
			wantDomain := map[string]any{"max_steps": float64(3)}
			if command == "sim" {
				wantDomain["samples"], wantDomain["seed"] = float64(2), "1"
			}
			if !reflect.DeepEqual(got.Domain, wantDomain) {
				t.Fatalf("domain = %v, want %v", got.Domain, wantDomain)
			}
			if len(got.Observations) != len(tc.wantReached) || !reflect.DeepEqual(got.Unreached, tc.wantUnreached) {
				t.Fatalf("incorrect observation results: %s", &out)
			}
			for i, want := range tc.wantReached {
				if got.Observations[i].Name != strings.Split(tc.observe, ",")[i] || got.Observations[i].Reached != want {
					t.Fatalf("incorrect observation results: %s", &out)
				}
			}
			if tc.status == "refuted" {
				c := got.Counterexample
				if c == nil || c.Step != 1 || !strings.Contains(string(c.State), "#bigint") || !strings.Contains(c.Rerun, "vergo model "+command) || strings.Contains(c.Rerun, "-backend apalache") != (backend != "") || !strings.Contains(got.Error, c.Path) {
					t.Fatalf("missing counterexample details: %s", &out)
				}
				data, err := os.ReadFile(c.Path)
				if err != nil {
					t.Fatal(err)
				}
				var saved struct {
					Kind, Mode, Seed, Rerun string
					ITF                     struct{ States []json.RawMessage }
				}
				if err := json.Unmarshal(data, &saved); err != nil || saved.Kind != "quint_model" || saved.Mode != command || saved.Rerun != c.Rerun || (command == "sim" && saved.Seed != "1") || len(saved.ITF.States) != 2 {
					t.Fatalf("saved counterexample %s: %v", data, err)
				}
			} else if got.Counterexample != nil {
				t.Fatalf("unexpected counterexample: %s", &out)
			}
			if _, err := os.Stat("_apalache-out"); !errors.Is(err, os.ErrNotExist) {
				t.Fatalf("expected no _apalache-out in the working directory, stat error: %v", err)
			}
		})
	}
}

func TestModelObservationSeed(t *testing.T) {
	dir := t.TempDir()
	spec := filepath.Join(dir, "tiny.qnt")
	if err := os.WriteFile(spec, []byte(modelTestSpec), 0600); err != nil {
		t.Fatal(err)
	}
	bin := filepath.Join(dir, "quint")
	const script = `#!/bin/sh
case "$1" in
 --version) echo 0.35.0; exit 0;;
 typecheck) exit 0;;
esac
for arg; do
 case "$arg" in
  --out=*) out=${arg#--out=};;
  --seed=*) seed=${arg#--seed=};;
  --observation=*) observe=yes;;
 esac
done
if [ "$observe" = yes ]; then
 [ "$seed" = 18446744073709551615 ] || exit 2
 echo '{"status":"observed"}' > "$out"
else
 echo '{"status":"ok","seed":18446744073709551615}' > "$out"
fi
`
	if err := os.WriteFile(bin, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("VERGO_QUINT_BIN", bin)
	var buf bytes.Buffer
	if err := runModel([]string{"sim", "-spec", spec, "-invariant", "good", "-observe", "first,second", "--json"}, &buf); err != nil {
		t.Fatal(err)
	}
	var receipt struct {
		Domain       struct{ Seed string }
		Observations []modelObservation
	}
	if err := json.Unmarshal(buf.Bytes(), &receipt); err != nil || receipt.Domain.Seed != "18446744073709551615" || len(receipt.Observations) != 2 {
		t.Fatalf("receipt: %s, %v", buf.String(), err)
	}
}

func TestModelText(t *testing.T) {
	requireQuint(t)
	t.Chdir(t.TempDir())
	if err := os.WriteFile("tiny.qnt", []byte(strings.Replace(modelTestSpec, "val first", "val number = x\n  val failing = Map(0 -> true, 1 -> true).get(x)\n  val first", 1)), 0o600); err != nil {
		t.Fatal(err)
	}
	model := func(invariant string, args ...string) (string, string) {
		var out bytes.Buffer
		err := run(append([]string{"model", "sim", "-spec", "tiny.qnt", "-max-steps", "3", "-samples", "2", "-seed", "1", "-invariant", invariant}, args...), &out)
		if err == nil {
			return out.String(), ""
		}
		return out.String(), err.Error()
	}
	if out, err := model("good", "-observe", "first"); err != "" || !strings.HasPrefix(out, "✓ ") || !strings.Contains(out, "The invariant good held in 2 random runs of up to 3 steps. The seed was 1.\n  Runs reached first.") {
		t.Error(out, err)
	}
	if out, err := model("bad"); out != "" || !strings.Contains(err, "1  step()  x = 1   <-- the invariant is false here") || !strings.Contains(err, "Run it again: vergo model sim") {
		t.Error(out, err)
	}
	// Quint prints nothing about an error in the middle of a run.
	if _, err := model("number"); !strings.Contains(err, "Expected boolean. Check that the invariant") {
		t.Error(err)
	}
	if _, err := model("failing"); !strings.Contains(err, "non-existing key") || !strings.Contains(err, "(tiny.qnt:8:") {
		t.Error(err)
	}
}

func TestModelRefutationWithoutWitness(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	const script = `#!/bin/sh
case "$1" in
 --version) echo 0.35.0; exit 0;;
 typecheck) exit 0;;
esac
for arg; do
 case "$arg" in
  --out=*) echo '{"status":"violation","seed":42}' > "${arg#--out=}";;
 esac
done
exit 1
`
	bin := filepath.Join(dir, "quint")
	if err := os.WriteFile(bin, []byte(script), 0700); err != nil {
		t.Fatal(err)
	}
	t.Setenv("VERGO_QUINT_BIN", bin)
	if err := os.WriteFile("tiny.qnt", []byte(modelTestSpec), 0600); err != nil {
		t.Fatal(err)
	}
	var out bytes.Buffer
	err := runModel([]string{"sim", "-spec", "tiny.qnt", "-invariant", "bad", "--json"}, &out)
	var got struct {
		Status         string
		Counterexample *quint.Counterexample
	}
	if err == nil || !strings.Contains(err.Error(), "could not save") || json.Unmarshal(out.Bytes(), &got) != nil || got.Status != "refuted" || got.Counterexample != nil {
		t.Fatalf("missing witness should preserve refutation with explicit diagnostic: %s, %v", &out, err)
	}
}
