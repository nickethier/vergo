// Package quint checks Quint models. Goint does it inside this process. Runner
// runs the Quint CLI, which only checks with Apalache need.
//
// This package is not for use by other modules. It is here because both the
// vergo command and the library for model tests need it, and any release can
// change it without notice.
package quint

import (
	"bytes"
	"context"
	"crypto/sha256"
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
		if clean != absRoot {
			data = withLF(data)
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

func withLF(data []byte) []byte {
	if !bytes.ContainsRune(data, '\r') {
		return data
	}
	data = bytes.ReplaceAll(data, []byte("\r\n"), []byte("\n"))
	return bytes.ReplaceAll(data, []byte("\r"), []byte("\n"))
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
	args := append([]string{"verify", "--backend=apalache"}, verifyFlags(opts.Main, opts.Invariant, opts.MaxSteps)...)
	out, err := r.runJSON(ctx, opts.Spec, "Apalache BMC", args, "ok", "violation")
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

func verifyFlags(main, invariant string, steps int) []string {
	var args []string
	if steps > 0 {
		args = append(args, "--max-steps="+strconv.Itoa(steps))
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
	status string
	raw    []byte
}

func (r *Runner) runJSON(ctx context.Context, spec, op string, args []string, success, failure string) (jsonOutput, error) {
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
	out, runErr := r.run(ctx, tmp, append(args, "--out-itf="+itfPath, "--out="+outputPath, spec)...)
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
		if err := r.needsJava(ctx); err != nil {
			return jsonOutput{}, err
		}
		return jsonOutput{}, out.diagnostic(op, fmt.Errorf("read result JSON (process: %v): %w", runErr, err))
	}
	status, err := parseResult(raw)
	if err != nil {
		return jsonOutput{}, out.diagnostic(op, fmt.Errorf("invalid result JSON (process: %v): %w", runErr, err))
	}
	// Without a status, Quint did not get as far as running the model.
	if status == "error" || status == "" {
		if found := apalacheErrors(raw); found != nil {
			return jsonOutput{}, found
		}
	}
	if status != expected {
		return jsonOutput{}, out.diagnostic(op, fmt.Errorf("unexpected result status %q; want %q (process: %v)", status, expected, runErr))
	}
	result := jsonOutput{commandOutput: out, status: status, raw: raw}
	if status == "violation" || status == "observed" {
		if status == "observed" {
			info, err := os.Lstat(itfPath)
			if err != nil || !info.Mode().IsRegular() || info.Size() > MaxWitnessBytes {
				result.captureErr = errors.New("missing, invalid or oversized observation witness")
				return result, nil
			}
		}
		result.itf, result.captureErr = os.ReadFile(itfPath)
	} else if _, err := os.Lstat(itfPath); !errors.Is(err, os.ErrNotExist) {
		return jsonOutput{}, fmt.Errorf("%s: unexpected ITF output for %q", op, status)
	}
	return result, nil
}

// parseResult returns the top-level status. Reject an ambiguous one instead of
// letting the JSON decoder accept the last value.
func parseResult(raw []byte) (string, error) {
	if !json.Valid(raw) {
		return "", errors.New("malformed JSON")
	}
	dec := json.NewDecoder(bytes.NewReader(raw))
	if token, _ := dec.Token(); token != json.Delim('{') {
		return "", errors.New("expected an object")
	}
	status, seen := "", false
	for dec.More() {
		key, err := dec.Token()
		if err != nil {
			return "", err
		}
		var value json.RawMessage
		if err := dec.Decode(&value); err != nil {
			return "", err
		}
		if key != "status" {
			continue
		}
		if seen || value[0] != '"' {
			return "", errors.New("invalid field \"status\"")
		}
		seen = true
		if err := json.Unmarshal(value, &status); err != nil {
			return "", err
		}
	}
	return status, nil
}

// apalacheErrors reads why Quint stopped. Quint prints nothing if that happens
// in the middle of a check.
func apalacheErrors(raw []byte) *ModelErrors {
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
