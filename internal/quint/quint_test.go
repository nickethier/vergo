package quint

import (
	"context"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"reflect"
	"strconv"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/itf"
)

func writeFile(t *testing.T, path, contents string, mode os.FileMode) string {
	t.Helper()
	if err := os.WriteFile(path, []byte(contents), mode); err != nil {
		t.Fatal(err)
	}
	return path
}

func TestResolve(t *testing.T) {
	dir := t.TempDir()
	t.Chdir(dir)
	t.Setenv("PATH", dir)
	fakeJava21 := filepath.Join(dir, "java21")
	if err := os.MkdirAll(filepath.Join(fakeJava21, "bin"), 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(fakeJava21, "bin", "java"), "#!/bin/sh\necho 'openjdk version \"21.0.1\"' >&2\n", 0o755)
	t.Setenv("VERGO_JAVA_HOME", "/override-java")
	t.Setenv("JAVA_HOME", fakeJava21)
	t.Setenv("VERGO_QUINT_BIN", "")
	if _, err := Resolve(); err == nil {
		t.Fatal("resolved a missing Quint executable")
	}
	localDir := filepath.Join(dir, "node_modules", ".bin")
	if err := os.MkdirAll(localDir, 0o755); err != nil {
		t.Fatal(err)
	}
	writeFile(t, filepath.Join(localDir, "quint"), "#!/bin/sh\n", 0o755)
	if _, err := Resolve(); err == nil {
		t.Fatal("implicitly resolved untrusted ./node_modules/.bin/quint from cwd")
	}
	onPATH := filepath.Join(dir, "quint")
	override := filepath.Join(dir, "quint-override")
	check := func(bin, java string) {
		t.Helper()
		r, err := Resolve()
		if err != nil || r.Bin != bin || r.JavaHome != java {
			t.Fatalf("Resolve() = %+v, %v; want %s, %s", r, err, bin, java)
		}
	}
	writeFile(t, onPATH, "#!/bin/sh\n", 0o755)
	check(onPATH, "/override-java")
	writeFile(t, override, "#!/bin/sh\n", 0o755)
	t.Setenv("VERGO_QUINT_BIN", "./quint-override")
	t.Setenv("VERGO_JAVA_HOME", "")
	check(override, fakeJava21)
	t.Setenv("VERGO_QUINT_BIN", filepath.Join(dir, "missing"))
	if _, err := Resolve(); err == nil {
		t.Fatal("invalid override silently fell back to PATH")
	}
}

func TestSpecClosureSHA256(t *testing.T) {
	dir := t.TempDir()
	lib := writeFile(t, filepath.Join(dir, "lib.qnt"), "module lib { pure val k = 1 }\n", 0o600)
	root := writeFile(t, filepath.Join(dir, "main.qnt"), "module main {\n  import lib.* from \"./lib\"\n  pure val v = k\n}\n", 0o600)
	d1, files1, err := SpecClosureSHA256(root)
	if err != nil || len(d1) != 64 || len(files1) != 2 {
		t.Fatalf("SpecClosureSHA256 = %q, %v, %v", d1, files1, err)
	}
	writeFile(t, lib, "module lib { pure val k = 2 }\n", 0o600)
	d2, _, err := SpecClosureSHA256(root)
	if err != nil || d2 == d1 {
		t.Fatalf("imported module edit did not change closure digest: %q vs %q (%v)", d1, d2, err)
	}
	bare := writeFile(t, filepath.Join(dir, "bare.qnt"), "module bare {\n  import lib.* from \"lib\"\n  pure val v = k\n}\n", 0o600)
	b1, bfiles, err := SpecClosureSHA256(bare)
	if err != nil || len(bfiles) != 2 {
		t.Fatalf("bare import not included in closure: %q, %v, %v", b1, bfiles, err)
	}
	writeFile(t, lib, "module lib { pure val k = 3 }\n", 0o600)
	b2, _, err := SpecClosureSHA256(bare)
	if err != nil || b2 == b1 {
		t.Fatalf("bare imported module edit did not change closure digest: %q vs %q (%v)", b1, b2, err)
	}
}

func TestSimulateExitAndJSON(t *testing.T) {
	for _, tt := range []struct {
		name, body string
		exit       string
		want, seed string
	}{
		{"success", `{"status":"ok","seed":18446744073709551615}`, "0", "simulated", "18446744073709551615"},
		{"violation", `{"status":"violation","seed":"1"}`, "1", "refuted", "1"},
		{"unseeded violation", `{"status":"violation"}`, "1", "refuted", ""},
		{"missing seed", `{"status":"ok"}`, "0", "", ""},
		{"blank seed", `{"status":"ok","seed":" "}`, "0", "", ""},
		{"failure with success JSON", `{"status":"ok"}`, "1", "", ""},
		{"success with violation JSON", `{"status":"violation"}`, "0", "", ""},
		{"unexpected exit", `{"status":"violation"}`, "2", "", ""},
		{"unknown status", `{"status":"error"}`, "0", "", ""},
		{"wrong status type", `{"status":17}`, "0", "", ""},
		{"duplicate status", `{"status":"error","status":"ok"}`, "0", "", ""},
		{"malformed JSON", `{"status":"ok"`, "0", "", ""},
		{"missing JSON", "", "0", "", ""},
	} {
		t.Run(tt.name, func(t *testing.T) {
			script := "#!/bin/sh\n"
			if tt.body != "" {
				script += `for arg; do case "$arg" in --out=*) printf '%s' '` + tt.body + `' > "${arg#--out=}";; esac; done` + "\n"
			}
			r := Runner{Bin: writeFile(t, filepath.Join(t.TempDir(), "quint"), script+"exit "+tt.exit+"\n", 0o755)}
			got, err := r.Simulate(t.Context(), SimOpts{Spec: "tiny.qnt"})
			if tt.want == "" {
				if err == nil || got != nil {
					t.Fatalf("Simulate() = %+v, %v; want hard error", got, err)
				}
			} else if err != nil || got.Status != tt.want || got.Seed != tt.seed || string(got.RawJSON) != tt.body {
				t.Fatalf("Simulate() = %+v, %v; want %s with seed and raw JSON", got, err, tt.want)
			}
		})
	}
}

func TestCanceledRun(t *testing.T) {
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	r := Runner{Bin: "quint"}
	if _, err := r.Simulate(ctx, SimOpts{Spec: "tiny.qnt"}); !errors.Is(err, context.Canceled) {
		t.Fatalf("Simulate() error = %v; want context.Canceled", err)
	}
}

func TestGenerateMBTArgumentsAndTraceOrdering(t *testing.T) {
	for _, samples := range []struct{ given, want int }{{0, 3}, {1, 3}, {12, 12}} {
		dir := t.TempDir()
		r := Runner{Bin: writeFile(t, filepath.Join(dir, "quint"), `#!/bin/sh
set -eu
for arg; do
  case "$arg" in
    --max-samples=*) samples=${arg#*=};;
    --seed=*) seed=${arg#*=};;
    --out-itf=*) trace=${arg#*=};;
  esac
done
[ "$seed" = 1 ]
printf '%s' "$samples"
for seq in 10 2 1; do
  printf '{}' > "${trace%/*}/trace_$seq.itf.json"
done
`, 0o755)}
		out := filepath.Join(dir, "traces")
		opts := GenerateOpts{Spec: "tiny.qnt", OutDir: out, Traces: 3, MaxSamples: samples.given, Seed: "1"}
		got, err := r.GenerateMBT(t.Context(), opts)
		if err != nil {
			t.Fatal(err)
		}
		want := []string{filepath.Join(out, "trace_1.itf.json"), filepath.Join(out, "trace_2.itf.json"), filepath.Join(out, "trace_10.itf.json")}
		if !reflect.DeepEqual(got.TraceFiles, want) || got.Stdout != strconv.Itoa(samples.want) || got.Seed != "1" {
			t.Fatalf("GenerateMBT(%+v) = %+v; want traces %v, max-samples %d and seed 1", opts, got, want, samples.want)
		}
		if _, err := r.GenerateMBT(t.Context(), opts); err == nil {
			t.Fatal("GenerateMBT accepted stale traces")
		}
	}
}

const tiny = `module tiny {
  var x: int
  action init = x' = 0
  action step = x' = x + 1
  val good = x >= 0
  val bad = x == 0
  val initial = x == 0
  val reached = x == 2
  val later = x == 3
}
`

func integrationRunner(t *testing.T) (*Runner, context.Context) {
	t.Helper()
	r, err := Resolve()
	if err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" || os.Getenv("VERGO_QUINT_BIN") != "" || !errors.Is(err, exec.ErrNotFound) {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	ctx, cancel := context.WithTimeout(t.Context(), 2*time.Minute)
	t.Cleanup(cancel)
	return r, ctx
}

func TestQuintTypecheck(t *testing.T) {
	r, ctx := integrationRunner(t)
	dir := t.TempDir()
	spec := writeFile(t, filepath.Join(dir, "tiny.qnt"), tiny, 0o644)
	if version, err := r.Version(ctx); err != nil || version == "" {
		t.Fatalf("Version() = %q, %v", version, err)
	}
	if err := r.Typecheck(ctx, spec); err != nil {
		t.Fatal(err)
	}
	for _, broken := range []string{"module tiny { val invalid = }", "module tiny { val invalid = 1 + true }"} {
		writeFile(t, spec, broken, 0o644)
		if err := r.Typecheck(ctx, spec); err == nil {
			t.Fatalf("Typecheck accepted %q", broken)
		}
	}
}

func TestQuintGenerateMBT(t *testing.T) {
	r, ctx := integrationRunner(t)
	dir := t.TempDir()
	spec := writeFile(t, filepath.Join(dir, "tiny.qnt"), tiny, 0o644)
	out := filepath.Join(dir, "new", "traces")
	opts := GenerateOpts{Spec: spec, Main: "tiny", Invariant: "good", OutDir: out, Traces: 5, MaxSteps: 3, Seed: "1"}
	got, err := r.GenerateMBT(ctx, opts)
	if err != nil {
		t.Fatal(err)
	}
	var want []string
	for i := range 5 {
		want = append(want, filepath.Join(out, "trace_"+strconv.Itoa(i)+".itf.json"))
	}
	if !reflect.DeepEqual(got.TraceFiles, want) || got.Seed != "1" || got.OutDir != out {
		t.Fatalf("GenerateMBT() = %+v; want paths %v, seed 1, out dir %s", got, want, out)
	}
	opts.Invariant, opts.OutDir = "bad", filepath.Join(dir, "refuted")
	_, err = r.GenerateMBT(ctx, opts)
	var violation *InvariantError
	if !errors.As(err, &violation) || violation.Invariant != "bad" {
		t.Fatalf("GenerateMBT(bad) error = %v; want an invariant violation", err)
	}
	if tr, err := itf.ReadFile(violation.Trace); err != nil || len(tr.States) < 2 || tr.States[1].Action == "" {
		t.Fatalf("no steps to the violation: %v %v", tr, err)
	}
}

func TestQuintSimulate(t *testing.T) {
	r, ctx := integrationRunner(t)
	spec := writeFile(t, filepath.Join(t.TempDir(), "tiny.qnt"), tiny, 0o644)
	for _, tc := range []struct {
		invariant, status string
		violations        int
	}{{"good", "simulated", 0}, {"bad", "refuted", 1}} {
		got, err := r.Simulate(ctx, SimOpts{Spec: spec, Main: "tiny", Invariant: tc.invariant, Samples: 2, MaxSteps: 3, Seed: "1"})
		if err != nil || got.Status != tc.status || got.Violations != tc.violations {
			t.Fatalf("Simulate(%s) = %+v, %v; want %s with %d violations", tc.invariant, got, err, tc.status, tc.violations)
		}
	}
}

func TestQuintCheckObservations(t *testing.T) {
	r, ctx := integrationRunner(t)
	spec := writeFile(t, filepath.Join(t.TempDir(), "tiny.qnt"), tiny, 0o644)
	check := func(names []string, want []bool) {
		t.Helper()
		got, err := r.CheckObservations(ctx, spec, "tiny", names, 2, 3, "1")
		if err != nil || len(got) != len(want) {
			t.Fatalf("CheckObservations(%v) returned %d results, %v", names, len(got), err)
		}
		for i, result := range got {
			if result.Reached != want[i] || result.Name != names[i] || len(result.RawJSON) == 0 {
				t.Fatalf("observation %q reached = %t, want %t (result name %q)", names[i], result.Reached, want[i], result.Name)
			}
		}
	}
	check([]string{"reached", "later"}, []bool{true, true})
	writeFile(t, spec, strings.Replace(tiny, "x' = x + 1", "x' = x", 1), 0o644)
	check([]string{"reached", "later"}, []bool{false, false})
	check([]string{"initial", "reached"}, []bool{true, false})
	if got, err := r.CheckObservations(ctx, spec, "tiny", []string{"initial", "undefinedGoal"}, 2, 3, "1"); err == nil || got != nil {
		t.Fatalf("CheckObservations with undefined goal = %v, %v; want hard error", got, err)
	}
}

func TestQuintVerifyBMC(t *testing.T) {
	r, ctx := integrationRunner(t)
	dir := t.TempDir()
	t.Chdir(dir)
	scratch := t.TempDir()
	t.Setenv("TMPDIR", scratch)
	writeFile(t, filepath.Join(dir, "tiny.qnt"), tiny, 0o644)
	for _, tc := range []struct{ invariant, status string }{{"good", "checked_bounded"}, {"bad", "refuted"}} {
		got, err := r.VerifyBMC(ctx, BMCOpts{Spec: "tiny.qnt", Main: "tiny", Invariant: tc.invariant, MaxSteps: 3})
		if err != nil || got.Status != tc.status {
			t.Fatalf("VerifyBMC(%s) = %+v, %v; want %s", tc.invariant, got, err, tc.status)
		}
	}
	for path, want := range map[string][]string{dir: {"tiny.qnt"}, scratch: {}} {
		entries, err := os.ReadDir(path)
		if err != nil {
			t.Fatal(err)
		}
		names := make([]string, 0, len(entries))
		for _, entry := range entries {
			names = append(names, entry.Name())
		}
		if !reflect.DeepEqual(names, want) {
			t.Fatalf("stray files in %s: %v; want %v", path, names, want)
		}
	}
}

func TestClosureTracksMultilineImports(t *testing.T) {
	dir := t.TempDir()
	root := writeFile(t, filepath.Join(dir, "root.qnt"), `module root {
 /* import fake.* from "./missing" */
 import lib.* from
   "./lib"
 action step = x' = x
 }`, 0600)
	writeFile(t, filepath.Join(dir, "lib.qnt"), `module lib { import dep.* from /* comment */ "./dep" }`, 0600)
	dep := writeFile(t, filepath.Join(dir, "dep.qnt"), "module dep { pure val k = 1 }", 0600)
	before, files, err := SpecClosureSHA256(root)
	if err != nil || len(files) != 3 {
		t.Fatalf("files %v, err %v", files, err)
	}
	writeFile(t, dep, "module dep { pure val k = 2 }", 0600)
	after, _, err := SpecClosureSHA256(root)
	if err != nil || before == after {
		t.Fatalf("dependency edit went undetected: %v", err)
	}
	if err := os.Remove(dep); err != nil {
		t.Fatal(err)
	}
	if _, _, err := SpecClosureSHA256(root); err == nil {
		t.Fatal("accepted missing dependency")
	}
}

func TestClosureMatchesQuintImportStems(t *testing.T) {
	dir := t.TempDir()
	root := writeFile(t, filepath.Join(dir, "root.qnt"), `module root { import lib.* from "./lib.qnt" }`, 0600)
	writeFile(t, filepath.Join(dir, "lib.qnt"), "module decoy {}", 0600)
	dep := writeFile(t, filepath.Join(dir, "lib.qnt.qnt"), "module lib {}", 0600)
	before, files, err := SpecClosureSHA256(root)
	if err != nil || files["lib.qnt.qnt"] == "" || len(files) != 2 {
		t.Fatalf("wrong import closure: %v, %v", files, err)
	}
	writeFile(t, dep, "module lib { pure val k = 2 }", 0600)
	if after, _, err := SpecClosureSHA256(root); err != nil || after == before {
		t.Fatalf("dependency edit went undetected: %v", err)
	}
	if _, err := localImports([]byte(`import lib.* from "./a\tb"`)); err == nil {
		t.Fatal("accepted ambiguous escape in import")
	}
}

// Without Java, Quint exits with status 1 and says nothing.
func TestVerifyWithoutJava(t *testing.T) {
	dir := t.TempDir()
	write := func(name, script string) string {
		path := filepath.Join(dir, name)
		if err := errors.Join(os.MkdirAll(filepath.Dir(path), 0o700), os.WriteFile(path, []byte("#!/bin/sh\n"+script+"\n"), 0o700)); err != nil {
			t.Fatal(err)
		}
		return path
	}
	bin := write("quint", "exit 1")
	write("old/bin/java", `echo 'openjdk version "17.0.2" 2022-01-18' >&2`)
	write("new/bin/java", `echo 'openjdk version "21.0.2" 2024-01-16' >&2`)
	for home, want := range map[string]string{
		"missing": "needs Java 21 or newer, and Vergo found none",
		"old":     "needs Java 21 or newer, and Vergo found version 17",
		"new":     "read result JSON",
	} {
		r := &Runner{Bin: bin, JavaHome: filepath.Join(dir, home)}
		_, err := r.VerifyBMC(t.Context(), BMCOpts{Spec: "x.qnt", Invariant: "safe", MaxSteps: 1})
		if err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: %v", home, err)
		}
		if _, err := r.Simulate(t.Context(), SimOpts{Spec: "x.qnt", Invariant: "safe"}); err == nil || strings.Contains(err.Error(), "Java") {
			t.Errorf("simulation: %v", err)
		}
	}
}
