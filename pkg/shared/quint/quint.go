// Package quint runs the Quint CLI and checks its machine-readable results.
//
// This package is not for use by other modules. It is here because both the
// vergo command and the library for model tests need it, and any release can
// change it without notice.
package quint

import (
	"bytes"
	"context"
	"crypto/rand"
	"crypto/sha256"
	"encoding/binary"
	"encoding/json"
	"errors"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"
)

// Runner invokes Quint using trusted executable configuration. JavaHome
// applies to Apalache.
type Runner struct {
	Bin      string
	JavaHome string
	// Home replaces QUINT_HOME unless it is empty.
	Home string
}

// Resolve finds Quint through VERGO_QUINT_BIN, then on PATH, then where vergo
// setup installs it. The error is exec.ErrNotFound if it is in none of these.
func Resolve() (*Runner, error) {
	var bin string
	var err error
	if override := os.Getenv("VERGO_QUINT_BIN"); override != "" {
		bin, err = exec.LookPath(override)
		if err != nil {
			return nil, fmt.Errorf("VERGO_QUINT_BIN: %w", err)
		}
	} else {
		bin, err = exec.LookPath("quint")
		if errors.Is(err, exec.ErrNotFound) {
			bin, err = findBundled()
		}
		if errors.Is(err, exec.ErrNotFound) {
			return nil, fmt.Errorf("Quint not found. Run vergo setup -quint to install it, or set VERGO_QUINT_BIN: %w", exec.ErrNotFound)
		}
		if err != nil {
			return nil, fmt.Errorf("resolve Quint: %w", err)
		}
	}
	bin, err = filepath.Abs(bin)
	if err != nil {
		return nil, fmt.Errorf("resolve Quint path: %w", err)
	}
	r := &Runner{Bin: bin, JavaHome: JavaHome()}
	// VERGO_QUINT_BIN can name this copy too.
	if dir, err := Bundled(); err == nil && BundledRunner(dir).Bin == bin {
		r.Home = BundledRunner(dir).Home
	}
	return r, nil
}

// JavaHome finds a Java for Apalache. It is empty for the one on PATH.
func JavaHome() string {
	javaHome := os.Getenv("VERGO_JAVA_HOME")
	if javaHome == "" {
		envJava := os.Getenv("JAVA_HOME")
		javaBin := "java"
		if envJava != "" {
			javaBin = filepath.Join(envJava, "bin", "java")
		}
		if javaAtLeast21(javaBin) {
			javaHome = envJava
		} else {
			javaHome = findJava21Home()
			if javaHome == "" {
				javaHome = envJava
			}
		}
	}
	return javaHome
}

func findJava21Home() string {
	candidates := []string{
		"/usr/lib/jvm/zulu-21-amd64",
		"/usr/lib/jvm/java-21-openjdk-amd64",
	}
	if home, err := os.UserHomeDir(); err == nil && home != "" {
		candidates = append(candidates, filepath.Join(home, ".jenv", "versions", "21"))
	}
	for _, dir := range candidates {
		if info, err := os.Stat(dir); err == nil && info.IsDir() && javaAtLeast21(filepath.Join(dir, "bin", "java")) {
			return dir
		}
	}
	return ""
}

func javaAtLeast21(javaBin string) bool {
	return JavaMajor(context.Background(), javaBin, 2*time.Second) >= 21
}

// JavaMajor returns the major version that javaBin -version reports, or 0.
func JavaMajor(ctx context.Context, javaBin string, timeout time.Duration) int {
	ctx, cancel := context.WithTimeout(ctx, timeout)
	defer cancel()
	out, err := exec.CommandContext(ctx, javaBin, "-version").CombinedOutput()
	if err != nil {
		return 0
	}
	_, version, _ := strings.Cut(string(out), `version "`)
	major, _, _ := strings.Cut(version, `"`)
	major, _, _ = strings.Cut(major, ".")
	major, _, _ = strings.Cut(major, "-")
	n, _ := strconv.Atoi(major)
	return n
}

// needsJava explains a failed check if Java is missing or too old. Quint says
// nothing about it.
func (r *Runner) needsJava(ctx context.Context) error {
	javaBin := "java"
	if r.JavaHome != "" {
		javaBin = filepath.Join(r.JavaHome, "bin", "java")
	}
	found := "found none"
	switch n := JavaMajor(ctx, javaBin, 10*time.Second); {
	case n >= 21 || ctx.Err() != nil:
		return nil
	case n > 0:
		found = fmt.Sprintf("found version %d", n)
	}
	return fmt.Errorf("Apalache needs Java 21 or newer, and Vergo %s. Install a JDK, or set VERGO_JAVA_HOME to its directory. Other checks of the model need no Java", found)
}

func FileSHA256(path string) (string, error) {
	f, err := os.Open(path)
	if err != nil {
		return "", err
	}
	defer f.Close()
	hash := sha256.New()
	if _, err := io.Copy(hash, f); err != nil {
		return "", err
	}
	return fmt.Sprintf("%x", hash.Sum(nil)), nil
}

// SpecClosureSHA256 hashes specPath together with all transitively imported
// local relative Quint modules (from "./..." or "../...").
func SpecClosureSHA256(specPath string) (string, map[string]string, error) {
	absRoot, err := filepath.Abs(specPath)
	if err != nil {
		return "", nil, err
	}
	rootDir := filepath.Dir(absRoot)
	files := make(map[string]string)
	visited := make(map[string]bool)

	var visit func(absPath string) error
	visit = func(absPath string) error {
		clean := filepath.Clean(absPath)
		if visited[clean] {
			return nil
		}
		visited[clean] = true
		data, err := os.ReadFile(clean)
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(rootDir, clean)
		if err != nil {
			rel = filepath.Base(clean)
		}
		rel = filepath.ToSlash(rel)
		files[rel] = fmt.Sprintf("%x", sha256.Sum256(data))

		// Quint 0.35 reads the entry file verbatim. Its source resolver
		// normalizes imported files to LF before parsing line comments.
		// Keep hashing the exact bytes above.
		if clean != absRoot && bytes.ContainsRune(data, '\r') {
			data = bytes.ReplaceAll(data, []byte("\r\n"), []byte("\n"))
			data = bytes.ReplaceAll(data, []byte("\r"), []byte("\n"))
		}
		imports, err := localImports(data)
		if err != nil {
			return fmt.Errorf("scan imports in %s: %w", rel, err)
		}
		for _, target := range imports {
			if err := visit(filepath.Join(filepath.Dir(clean), target)); err != nil {
				return fmt.Errorf("imported by %s: %w", rel, err)
			}
		}
		return nil
	}
	if err := visit(absRoot); err != nil {
		return "", nil, err
	}
	keys := make([]string, 0, len(files))
	for k := range files {
		keys = append(keys, k)
	}
	slices.Sort(keys)
	if len(keys) == 1 {
		return files[keys[0]], files, nil
	}
	h := sha256.New()
	for _, k := range keys {
		fmt.Fprintf(h, "%s\x00%s\n", k, files[k])
	}
	return fmt.Sprintf("%x", h.Sum(nil)), files, nil
}

func randomSeed() (string, error) {
	var b [8]byte
	if _, err := rand.Read(b[:]); err != nil {
		return "", fmt.Errorf("generate random seed: %w", err)
	}
	return strconv.FormatUint(binary.LittleEndian.Uint64(b[:]), 10), nil
}

func (r *Runner) Version(ctx context.Context) (string, error) {
	out, err := r.run(ctx, "", "--version")
	if err != nil {
		return "", out.diagnostic("read version", err)
	}
	version := strings.TrimSpace(out.stdout)
	if version == "" {
		return "", out.diagnostic("read version", errors.New("empty version"))
	}
	patch, ok := strings.CutPrefix(version, "0.35.")
	if _, err := strconv.ParseUint(patch, 10, 64); !ok || err != nil {
		return "", fmt.Errorf("unsupported Quint version %q (install @informalsystems/quint@0.35.0)", version)
	}
	return version, nil
}

func (r *Runner) Typecheck(ctx context.Context, spec string) error {
	spec, err := specPath(spec)
	if err != nil {
		return err
	}
	out, err := r.run(ctx, "", "typecheck", spec)
	if err != nil {
		if exit := new(exec.ExitError); errors.As(err, &exit) && strings.Contains(out.stderr, "Error [QNT") {
			return fmt.Errorf("Quint cannot compile the model:\n%s", strings.TrimSpace(out.stderr))
		}
		return out.diagnostic("typecheck", err)
	}
	return nil
}

type GenerateOpts struct {
	Spec, Main, Invariant, OutDir string
	Traces, MaxSamples, MaxSteps  int
	Seed                          string
}

type GenerateResult struct {
	OutDir         string
	TraceFiles     []string
	Seed           string
	Duration       time.Duration
	Stdout, Stderr string
}

// GenerateMBT requires an output directory without existing ITF traces so that
// stale or overwritten traces cannot be counted as results of this run.
func (r *Runner) GenerateMBT(ctx context.Context, opts GenerateOpts) (*GenerateResult, error) {
	spec, err := specPath(opts.Spec)
	if err != nil {
		return nil, err
	}
	if opts.OutDir == "" || opts.Traces <= 0 {
		return nil, errors.New("Quint MBT requires an output directory and a positive trace count")
	}
	if strings.Contains(opts.OutDir, "{seq}") {
		return nil, errors.New("Quint MBT output directory must not contain the {seq} placeholder")
	}
	if err := os.MkdirAll(opts.OutDir, 0o755); err != nil {
		return nil, fmt.Errorf("create Quint trace directory: %w", err)
	}
	entries, err := os.ReadDir(opts.OutDir)
	if err != nil {
		return nil, err
	}
	for _, entry := range entries {
		if strings.HasSuffix(entry.Name(), ".itf.json") {
			return nil, fmt.Errorf("Quint trace directory %q contains an existing ITF trace: %s", opts.OutDir, entry.Name())
		}
	}
	seed := opts.Seed
	if seed == "" {
		seed, err = randomSeed()
		if err != nil {
			return nil, err
		}
	}
	args := []string{"run", "--backend=rust", "--mbt", "--n-traces=" + strconv.Itoa(opts.Traces)}
	args = append(args, runFlags(opts.Main, opts.Invariant, max(opts.MaxSamples, opts.Traces), opts.MaxSteps, seed)...)
	args = append(args, "--out-itf="+filepath.Join(opts.OutDir, "trace_{seq}.itf.json"), spec)
	out, err := r.run(ctx, "", args...)
	if err != nil && strings.Contains(out.stderr, "Invariant violated") {
		return nil, &InvariantError{Invariant: opts.Invariant, Trace: violatingTrace(opts.OutDir)}
	}
	if err != nil {
		return nil, out.diagnostic("generate MBT traces", err)
	}
	files, err := listTraces(opts.OutDir)
	if err != nil {
		return nil, out.diagnostic("generate MBT traces", err)
	}
	if len(files) != opts.Traces {
		return nil, out.diagnostic("generate MBT traces", fmt.Errorf("got %d ITF traces, want %d", len(files), opts.Traces))
	}
	return &GenerateResult{opts.OutDir, files, seed, out.duration, out.stdout, out.stderr}, nil
}

// InvariantError reports that the model broke its own invariant, so its
// traces cannot be used as tests.
type InvariantError struct {
	Invariant string
	Trace     string // The file with the steps, or empty.
}

func (e *InvariantError) Error() string {
	return fmt.Sprintf("the model breaks its own invariant %s", e.Invariant)
}

// Quint numbers the traces from the most interesting one, so the first is a
// shortest violation.
func violatingTrace(dir string) string {
	files, err := listTraces(dir)
	if err != nil || len(files) == 0 {
		return ""
	}
	data, err := os.ReadFile(files[0])
	if err != nil {
		return ""
	}
	var trace struct {
		Meta struct{ Status string } `json:"#meta"`
	}
	if json.Unmarshal(data, &trace) != nil || trace.Meta.Status != "violation" {
		return ""
	}
	return files[0]
}

func listTraces(dir string) ([]string, error) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return nil, err
	}
	bySeq := make(map[int]string)
	var order []int
	for _, entry := range entries {
		stem, ok := strings.CutSuffix(entry.Name(), ".itf.json")
		if !ok {
			continue
		}
		seq, hasPrefix := strings.CutPrefix(stem, "trace_")
		n, err := strconv.Atoi(seq)
		if !hasPrefix || err != nil || n < 0 || !entry.Type().IsRegular() {
			return nil, fmt.Errorf("unexpected Quint trace file %q", entry.Name())
		}
		if _, exists := bySeq[n]; exists {
			return nil, fmt.Errorf("duplicate Quint trace sequence %d", n)
		}
		bySeq[n] = filepath.Join(dir, entry.Name())
		order = append(order, n)
	}
	slices.Sort(order)
	files := make([]string, 0, len(order))
	for _, n := range order {
		files = append(files, bySeq[n])
	}
	return files, nil
}

type SimOpts struct {
	Spec, Main, Invariant string
	Samples, MaxSteps     int
	Seed                  string
	NameSteps             bool // Record the action and picks of each step in a counterexample.
}

type SimResult struct {
	Failure        *ModelFailure
	Status         string
	Seed           string
	Duration       time.Duration
	Violations     int
	Longest        int // Steps of the longest run, or -1 if Quint did not say.
	RawJSON        []byte
	Stdout, Stderr string
}

// NoSteps explains a simulation whose Longest is 0. Its invariant was checked
// in initial states only.
const NoSteps = "no random run of the model took a step" + onlyInitial

// StuckModel explains a bounded check whose result is Stuck.
const StuckModel = "the model never takes a step" + onlyInitial

const onlyInitial = `, so the invariant was only checked at the start.
Every action of the model is impossible in its initial state. A common reason is a nondet in step that picks from a set which is still empty. That stops the actions that do not use it too. Move such a nondet into the action that needs it.`

func (r *Runner) Simulate(ctx context.Context, opts SimOpts) (*SimResult, error) {
	args := []string{"run", "--backend=rust"}
	if opts.NameSteps {
		args = append(args, "--mbt")
	}
	args = append(args, runFlags(opts.Main, opts.Invariant, opts.Samples, opts.MaxSteps, opts.Seed)...)
	out, err := r.runJSON(ctx, opts.Spec, "simulation", args, "ok", "violation", false)
	if err != nil {
		return nil, err
	}
	// An explicit seed already binds the run. Otherwise require Quint to
	// provide the seed before the caller can claim reproducible sampling.
	if opts.Seed != "" {
		out.seed = opts.Seed
	} else if out.status == "ok" && strings.TrimSpace(out.seed) == "" {
		return nil, errors.New("Quint simulation returned no seed")
	}
	var failure *ModelFailure
	status, violations := "simulated", 0
	if out.status == "violation" {
		status, violations = "refuted", 1
		failure = &ModelFailure{Mode: "sim", Seed: out.seed, Samples: opts.Samples, MaxSteps: opts.MaxSteps, ITF: out.itf, captureErr: out.captureErr}
	}
	return &SimResult{failure, status, out.seed, out.duration, violations, longestRun(out.raw), out.raw, out.stdout, out.stderr}, nil
}

// longestRun counts the steps of the trace in a result. Quint reports the
// longest one if no run broke the invariant.
func longestRun(raw []byte) int {
	var result struct{ Trace []json.RawMessage }
	if json.Unmarshal(raw, &result) != nil {
		return -1
	}
	return len(result.Trace) - 1
}

type ObservationOpts struct {
	Spec, Main, Observation string
	Samples, MaxSteps       int
	Seed                    string
}

type ObservationResult struct {
	Name     string
	Reached  bool
	Seed     string
	Duration time.Duration
	RawJSON  []byte
}

func (r *Runner) CheckObservation(ctx context.Context, opts ObservationOpts) (*ObservationResult, error) {
	if strings.TrimSpace(opts.Observation) == "" || strings.Contains(opts.Observation, ",") {
		return nil, errors.New("Quint observation check requires one observation name")
	}
	args := []string{"run", "--backend=rust", "--observation=" + opts.Observation}
	args = append(args, runFlags(opts.Main, "", opts.Samples, opts.MaxSteps, opts.Seed)...)
	out, err := r.runJSON(ctx, opts.Spec, fmt.Sprintf("check observation %q", opts.Observation), args, "observed", "not observed", false)
	if err != nil {
		return nil, err
	}
	return &ObservationResult{opts.Observation, out.status == "observed", out.seed, out.duration, out.raw}, nil
}

// CheckObservations checks each goal separately; Quint otherwise reports success
// when any of several observations is reached.
func (r *Runner) CheckObservations(ctx context.Context, spec, main string, observations []string, samples, maxSteps int, seed string) ([]ObservationResult, error) {
	results := make([]ObservationResult, 0, len(observations))
	for _, name := range observations {
		result, err := r.CheckObservation(ctx, ObservationOpts{spec, main, name, samples, maxSteps, seed})
		if err != nil {
			return nil, err
		}
		results = append(results, *result)
	}
	return results, nil
}

type BMCOpts struct {
	Spec, Main, Invariant string
	MaxSteps              int
	RequireSelectors      bool // require checked Quint IR selectors before pairing safety with witnesses
}

type BMCResult struct {
	Failure        *ModelFailure
	Status         string
	Stuck          bool // No step is possible, so only the initial states were checked. Apalache does not tell.
	Duration       time.Duration
	Stdout, Stderr string
}

func (r *Runner) VerifyBMC(ctx context.Context, opts BMCOpts) (*BMCResult, error) {
	if opts.RequireSelectors && (!validBMCSelectors(opts.Main, opts.Invariant) || opts.MaxSteps <= 0) {
		return nil, errors.New("bounded safety requires a module, invariant identifier and positive bound")
	}
	args := append([]string{"verify", "--backend=apalache"}, runFlags(opts.Main, opts.Invariant, 0, opts.MaxSteps, "")...)
	out, err := r.runJSON(ctx, opts.Spec, "Apalache BMC", args, "ok", "violation", true)
	if err != nil {
		return nil, err
	}
	if out.status == "ok" {
		if _, err := checkBMCStage(out, opts, ""); err != nil {
			return nil, fmt.Errorf("Apalache BMC: %w", err)
		}
	}
	var failure *ModelFailure
	status := "checked_bounded"
	if out.status == "violation" {
		status = "refuted"
		failure = &ModelFailure{Mode: "verify", Backend: BackendApalache, MaxSteps: opts.MaxSteps, ITF: out.itf, captureErr: out.captureErr}
	}
	return &BMCResult{Failure: failure, Status: status, Duration: out.duration, Stdout: out.stdout, Stderr: out.stderr}, nil
}

func specPath(spec string) (string, error) {
	if spec == "" {
		return "", errors.New("Quint requires a specification path")
	}
	return filepath.Abs(spec)
}

func runFlags(main, invariant string, samples, steps int, seed string) []string {
	var args []string
	if samples > 0 {
		args = append(args, "--max-samples="+strconv.Itoa(samples))
	}
	if steps > 0 {
		args = append(args, "--max-steps="+strconv.Itoa(steps))
	}
	if seed != "" {
		args = append(args, "--seed="+seed)
	}
	if main != "" {
		args = append(args, "--main="+main)
	}
	if invariant != "" {
		args = append(args, "--invariant="+invariant)
	}
	return args
}

type commandOutput struct {
	stdout, stderr string
	duration       time.Duration
}

func (o commandOutput) diagnostic(op string, err error) error {
	return o.diagnosticOf("quint", op, err)
}

func (o commandOutput) diagnosticOf(tool, op string, err error) error {
	return fmt.Errorf("%s %s: %w\nstdout: %s\nstderr: %s", tool, op, err, strings.TrimSpace(o.stdout), strings.TrimSpace(o.stderr))
}

func (r *Runner) command(ctx context.Context, dir string, args ...string) (*exec.Cmd, error) {
	if err := ctx.Err(); err != nil {
		return nil, err
	}
	if len(args) > 0 && args[0] == "verify" {
		port, err := freePort()
		if err != nil {
			return nil, fmt.Errorf("find a port for Apalache: %w", err)
		}
		args = slices.Insert(slices.Clone(args), 1, "--server-endpoint=localhost:"+strconv.Itoa(port))
	}
	// Bin comes from trusted runner configuration, not from the spec or its options.
	cmd := exec.CommandContext(ctx, r.Bin, args...)
	if r.Home != "" {
		cmd.Env = append(cmd.Environ(), "QUINT_HOME="+r.Home)
	}
	if dir != "" {
		// Resolve relative executable paths before changing the working directory.
		if cmd.Err == nil {
			path, err := filepath.Abs(cmd.Path)
			if err != nil {
				return nil, err
			}
			cmd.Path = path
		}
		cmd.Dir = dir
		// Apalache and its tools write scratch files outside _apalache-out too.
		cmd.Env = append(cmd.Environ(), "TMPDIR="+dir)
		if r.JavaHome != "" {
			home, err := filepath.Abs(r.JavaHome)
			if err != nil {
				return nil, err
			}
			cmd.Env = append(cmd.Env, "JAVA_HOME="+home, "PATH="+filepath.Join(home, "bin")+string(os.PathListSeparator)+os.Getenv("PATH"))
		}
	}
	return cmd, nil
}

// freePort finds a port for the server that Quint starts to check a model. On
// Quint's default port, a check could connect to the server of another check,
// which stops when that one ends.
func freePort() (int, error) {
	l, err := net.Listen("tcp", ":0")
	if err != nil {
		return 0, err
	}
	defer l.Close()
	return l.Addr().(*net.TCPAddr).Port, nil
}

func (r *Runner) run(ctx context.Context, dir string, args ...string) (commandOutput, error) {
	cmd, err := r.command(ctx, dir, args...)
	if err != nil {
		return commandOutput{}, err
	}
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	cmd.WaitDelay = 2 * time.Second
	start := time.Now()
	err = cmd.Run()
	if ctx.Err() != nil {
		err = ctx.Err()
	}
	return commandOutput{stdout.String(), stderr.String(), time.Since(start)}, err
}

type jsonOutput struct {
	itf        json.RawMessage
	captureErr error
	commandOutput
	status, seed string
	raw          []byte
}

func (r *Runner) runJSON(ctx context.Context, spec, op string, args []string, success, failure string, isolate bool) (jsonOutput, error) {
	spec, err := specPath(spec)
	if err != nil {
		return jsonOutput{}, err
	}
	tmp, err := os.MkdirTemp("", "vergo-quint-")
	if err != nil {
		return jsonOutput{}, err
	}
	defer os.RemoveAll(tmp)
	tmp, err = filepath.Abs(tmp)
	if err != nil {
		return jsonOutput{}, err
	}
	outputPath := filepath.Join(tmp, "result.json")
	itfPath := filepath.Join(tmp, "counterexample.itf.json")
	verify := args[0] == "verify"
	if verify || failure == "violation" {
		args = append(args, "--out-itf="+itfPath)
	}
	dir := ""
	if isolate {
		dir = tmp
	}
	out, runErr := r.run(ctx, dir, append(args, "--out="+outputPath, spec)...)
	expected := success
	if runErr != nil {
		var exit *exec.ExitError
		if !errors.As(runErr, &exit) || exit.ExitCode() != 1 {
			return jsonOutput{}, out.diagnostic(op, runErr)
		}
		expected = failure
	}
	raw, err := os.ReadFile(outputPath)
	if err != nil {
		if isolate {
			if err := r.needsJava(ctx); err != nil {
				return jsonOutput{}, err
			}
		}
		return jsonOutput{}, out.diagnostic(op, fmt.Errorf("read result JSON (process: %v): %w", runErr, err))
	}
	status, seed, err := parseResult(raw)
	if err != nil {
		return jsonOutput{}, out.diagnostic(op, fmt.Errorf("invalid result JSON (process: %v): %w", runErr, err))
	}
	// Without a status, Quint did not get as far as running the model.
	if status == "error" || status == "" {
		if found := modelErrors(raw); found != nil {
			return jsonOutput{}, found
		}
	}
	if status != expected {
		return jsonOutput{}, out.diagnostic(op, fmt.Errorf("unexpected result status %q; want %q (process: %v)", status, expected, runErr))
	}
	result := jsonOutput{commandOutput: out, status: status, seed: seed, raw: raw}
	if status == "violation" || (verify && status == "observed") {
		if status == "observed" {
			info, err := os.Lstat(itfPath)
			if err != nil || !info.Mode().IsRegular() || info.Size() > MaxWitnessBytes {
				result.captureErr = errors.New("missing, invalid or oversized observation witness")
				return result, nil
			}
		}
		result.itf, result.captureErr = os.ReadFile(itfPath)
	} else if verify {
		if _, err := os.Lstat(itfPath); !errors.Is(err, os.ErrNotExist) {
			return jsonOutput{}, fmt.Errorf("%s: unexpected ITF output for %q", op, status)
		}
	}
	return result, nil
}

// ModelErrors says why Quint could not run a model.
type ModelErrors struct{ List []ModelError }

// ModelError is one of them. File is empty if Quint does not know the place.
type ModelError struct {
	Text      string
	File      string
	Line, Col int // Counted from one.
}

func (e *ModelErrors) Error() string {
	var out []string
	for _, m := range e.List {
		text := m.Text
		if m.File != "" {
			text += fmt.Sprintf(" (%s:%d:%d)", filepath.Base(m.File), m.Line, m.Col)
		} else if strings.HasSuffix(text, "Expected boolean") {
			text += ". Check that the invariant is true or false in every state, and not a number for example"
		}
		out = append(out, text)
	}
	return "Quint could not run the model: " + strings.Join(out, "\n")
}

// modelErrors reads why Quint stopped. Quint prints nothing if that happens in
// the middle of a run.
func modelErrors(raw []byte) *ModelErrors {
	var result struct {
		Errors []struct {
			Explanation string
			Locs        []struct {
				Source string
				Start  struct{ Line, Col int }
			}
		}
	}
	if json.Unmarshal(raw, &result) != nil || len(result.Errors) == 0 {
		return nil
	}
	found := new(ModelErrors)
	for _, e := range result.Errors {
		m := ModelError{Text: strings.TrimSpace(e.Explanation)}
		if len(e.Locs) > 0 {
			// Quint counts from zero here.
			at := e.Locs[0]
			m.File, m.Line, m.Col = at.Source, at.Start.Line+1, at.Start.Col+1
		}
		found.List = append(found.List, m)
	}
	return found
}

// Only the top-level status and seed are part of the runner's contract. Reject
// ambiguous fields instead of letting the JSON decoder accept the last value.
func parseResult(raw []byte) (status, seed string, err error) {
	if !json.Valid(raw) {
		return "", "", errors.New("malformed JSON")
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	if token, _ := dec.Token(); token != json.Delim('{') {
		return "", "", errors.New("expected an object")
	}
	seen := make(map[string]bool)
	for dec.More() {
		token, err := dec.Token()
		if err != nil {
			return "", "", err
		}
		key := token.(string)
		var value json.RawMessage
		if err := dec.Decode(&value); err != nil {
			return "", "", err
		}
		var dst *string
		switch key {
		case "status":
			dst = &status
		case "seed":
			dst = &seed
		default:
			continue
		}
		if seen[key] {
			return "", "", fmt.Errorf("duplicate field %q", key)
		}
		seen[key] = true
		if value[0] == '"' {
			if err := json.Unmarshal(value, dst); err != nil {
				return "", "", err
			}
			continue
		}
		if key == "seed" {
			// Rust emits a u64. Preserve its decimal representation without a float conversion.
			if _, err := strconv.ParseUint(string(value), 10, 64); err == nil {
				seed = string(value)
				continue
			}
		}
		return "", "", fmt.Errorf("invalid field %q", key)
	}
	return status, seed, nil
}
