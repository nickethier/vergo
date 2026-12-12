// Package qd runs the C1 layered verification experiment. It does not certify
// equivalence between Go and Quint, or promote the ledger to an unbounded proof.
package qd

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"net"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strconv"
	"strings"
	"time"
)

type Packet struct {
	Version       int               `json:"version"`
	Inputs        map[string]string `json:"input_sha256"`
	Specs         map[string]string `json:"spec_sha256"`
	Tools         map[string]string `json:"toolchain_sha256"`
	TrustBoundary []string          `json:"trust_boundary"`
	Results       []Result          `json:"results"`
}

type Domain struct {
	InitialA    [2]int `json:"initial_a"`
	InitialB    [2]int `json:"initial_b"`
	TotalAtMost int    `json:"total_at_most,omitempty"`
	Amount      [2]int `json:"amount"`
	RequestIDs  []int  `json:"request_ids,omitempty"`
	MaxSteps    int    `json:"max_steps"`
	Samples     int    `json:"samples,omitempty"`
	Seed        string `json:"seed,omitempty"`
}

type Result struct {
	ID             string            `json:"id"`
	Tier           string            `json:"tier"`
	Engine         string            `json:"engine"`
	Status         string            `json:"status"`
	Claim          string            `json:"claim"`
	WallMS         int64             `json:"wall_ms"`
	Domain         *Domain           `json:"domain,omitempty"`
	Witnesses      map[string]int    `json:"witness_trace_counts,omitempty"`
	Counterexample json.RawMessage   `json:"counterexample,omitempty"`
	Digests        map[string]string `json:"artifact_sha256,omitempty"`
}

const (
	apalacheVersion = "0.62.4"
	rustVersion     = "0.8.0"
	samples         = 2000
	simSteps        = 12
	bmcSteps        = 4
	seed            = "19"
)

var witnesses = []string{"sawReserve", "sawCommit", "sawAbort", "sawRetry", "sawFull", "sawTwoPending"}
var witnessLine = regexp.MustCompile(`(?m)^(saw\w+) was observed in (\d+) trace\(s\) out of (\d+) explored `)

// Run expects the supplied PATH/JAVA_HOME and a fresh, private scratch directory.
// Experiment artifacts, including Apalache logs, go to scratch. Tool caches
// and Vergo's internal Lean temporary files remain tool-managed.
func Run(ctx context.Context, track, scratch string) (Packet, error) {
	root := filepath.Join(track, "../../../..")
	fixtures := filepath.Join(root, "research/quint/fixtures")
	fixture := filepath.Join(fixtures, "transfer")
	spec := filepath.Join(track, "ledger.qnt")
	proof := filepath.Join(root, "examples/move/Move.lean")
	refutation := filepath.Join(track, "overflow.lean")
	vergo := filepath.Join(scratch, "vergo")
	p := Packet{Version: 1, Inputs: map[string]string{}, Specs: map[string]string{}, Tools: map[string]string{}, TrustBoundary: []string{
		"Vergo checks the extracted Move model and IR/model agreement; Go extraction, compiler/runtime behavior and the Lean kernel remain trusted. No theorem about Ledger or synchronization is generated.",
		"The hand-reviewed bridge maps uint64 fields to nonnegative Quint ints, compares A < n and B + n >= 2^64, and maps the full returned tuple (A, B, ok), with unchanged balances on rejection and no wrap on success. No machine-checked Go/Quint refinement.",
		"The clean Go mutex critical sections are modeled as atomic Quint actions; C1-M1 instead splits the eligibility read from publication. Two IDs, one in-flight check per ID, rejected calls abstracted as stutter, successful retry as ghost observation, no fairness or Go scheduling model.",
		"Rust witness hits establish sampled reachability, not liveness; zero hits fail closed at this budget. Apalache checks only the given domain/depth. Quint translation, Apalache/Z3 and runtime behavior are trusted.",
		"Selected file hashes and Vergo's active-Go-input digest identify experiment inputs, not a hermetic build or runtime attestation. Tool hashes cover the named executables, wrapper, package lock, and JAR, not all linked/runtime libraries or a separately running Apalache server.",
	}}
	if err := hashFiles(p.Inputs, map[string]string{"transfer.go": filepath.Join(fixture, "transfer.go"), "fixtures/go.mod": filepath.Join(fixtures, "go.mod"), "track/go.mod": filepath.Join(track, "go.mod"), "runner": filepath.Join(track, "evidence.go"), "integration_test": filepath.Join(track, "experiment_test.go")}); err != nil {
		return p, err
	}
	if err := hashFiles(p.Specs, map[string]string{"ledger.qnt": spec, "move_contract": filepath.Join(root, "internal/contracts/move.lean"), "move_proof": proof, "overflow_refutation": refutation}); err != nil {
		return p, err
	}
	if _, err := command(ctx, root, "go", "build", "-o", vergo, "./cmd/vergo"); err != nil {
		return p, err
	}
	for _, name := range []string{"go", "quint", "java", "node"} {
		path, err := exec.LookPath(name)
		if err != nil {
			return p, err
		}
		if err := hashFiles(p.Tools, map[string]string{name: path}); err != nil {
			return p, err
		}
	}
	leanPath, err := command(ctx, root, "elan", "which", "lean")
	if err != nil {
		return p, err
	}
	if err := hashFiles(p.Tools, map[string]string{"vergo": vergo, "lean": strings.TrimSpace(string(leanPath)), "quint_package_lock": filepath.Join(root, "research/quint/package-lock.json")}); err != nil {
		return p, err
	}

	for _, fn := range []string{"Move", "MoveWrap"} {
		r, err := runLean(ctx, fixture, scratch, vergo, strings.TrimSpace(string(leanPath)), proof, refutation, fn)
		if err != nil {
			return p, err
		}
		p.Results = append(p.Results, r)
	}
	for _, tc := range []struct {
		id, step, invariant, claim string
		gate                       bool
	}{
		{"clean_sim", "step", "safe", "Sampled clean interleavings satisfy safe and hit all mandatory witnesses", true},
		{"deadlock", "deadStep", "safe", "Stuttering satisfies safety but does not exercise the protocol", true},
		{"lock_gap", "lockGapStep", "capacity", "C1-M1 can publish reservations checked against the same funds", false},
		{"double_commit", "doubleCommitStep", "noReplay", "C1-M2 can debit the same reservation twice", false},
	} {
		r, err := simulate(ctx, scratch, spec, tc.id, tc.step, tc.invariant, tc.claim, tc.gate)
		if err != nil {
			return p, err
		}
		p.Results = append(p.Results, r)
		if tc.id == "clean_sim" && r.Tier != "simulated" {
			return p, fmt.Errorf("clean Apalache claim blocked by reachability gate: %v", r.Witnesses)
		}
	}
	cleanDomain := ledgerDomain(bmcSteps)
	for _, tc := range []struct {
		id, module, init, step, invariant, claim string
		domain                                   Domain
	}{
		{"clean_bmc", "ledger", "init", "step", "safe", "No modeled clean safety violation within the bounded domain", cleanDomain},
		{"bounded_wrap", "bounded", "kernelInit", "kernelStep", "sameBoundedKernel", "C1-M3 is indistinguishable from Move for all 216 input tuples in 0..5", Domain{InitialA: [2]int{0, 5}, InitialB: [2]int{0, 5}, Amount: [2]int{0, 5}, MaxSteps: 1}},
	} {
		start := time.Now()
		endpoint, err := apalacheEndpoint()
		if err != nil {
			return p, err
		}
		b, err := command(ctx, scratch, "quint", "verify", spec, "--backend=apalache", "--apalache-version="+apalacheVersion, "--server-endpoint="+endpoint, "--main="+tc.module, "--init="+tc.init, "--step="+tc.step, "--invariant="+tc.invariant, "--max-steps="+strconv.Itoa(tc.domain.MaxSteps))
		if err != nil {
			return p, err
		}
		if !bytes.Contains(b, []byte("[ok] No violation found")) {
			return p, fmt.Errorf("%s: unrecognized Apalache result: %s", tc.id, tail(b))
		}
		p.Results = append(p.Results, Result{ID: tc.id, Tier: "checked_bounded", Engine: "apalache " + apalacheVersion, Status: "no_violation", Claim: tc.claim, WallMS: time.Since(start).Milliseconds(), Domain: &tc.domain})
	}
	home, err := os.UserHomeDir()
	if err != nil {
		return p, err
	}
	cache := filepath.Join(home, ".quint")
	return p, hashFiles(p.Tools, map[string]string{
		"rust_evaluator": filepath.Join(cache, "rust-evaluator-v"+rustVersion, "quint_evaluator"),
		"apalache_jar":   filepath.Join(cache, "apalache-dist-"+apalacheVersion, "apalache", "lib", "apalache.jar"),
	})
}

func runLean(ctx context.Context, fixture, scratch, vergo, lean, proof, refutation, fn string) (Result, error) {
	start := time.Now()
	base := []string{"-profile", "move", "-pkg", ".", "-func", fn}
	args := append(append([]string{"check"}, base...), "-proof", proof)
	out, runErr := execute(ctx, fixture, vergo, false, args...)
	var status struct {
		Status      string                  `json:"status"`
		Translation string                  `json:"translation"`
		Diagnostics string                  `json:"diagnostics"`
		IR          string                  `json:"ir_sha256"`
		Certificate string                  `json:"certificate_sha256"`
		Build       struct{ Digest string } `json:"build"`
	}
	if err := json.Unmarshal(out, &status); err != nil {
		return Result{}, fmt.Errorf("%s: invalid Vergo result (%v): %s", fn, runErr, tail(out))
	}
	r := Result{Engine: "vergo/lean", Status: status.Status, Digests: map[string]string{"go_build_inputs": status.Build.Digest, "vergo_ir": status.IR}}
	if len(status.Build.Digest) != 64 || len(status.IR) != 64 {
		return r, fmt.Errorf("%s: missing Vergo fingerprints", fn)
	}
	if fn == "Move" {
		if runErr != nil || status.Status != "model_proved" || status.Translation != "record_ir_model_agreement" {
			return r, fmt.Errorf("Move proof not established: %v: %s", runErr, tail(out))
		}
		r.ID, r.Tier, r.Claim = "lean_move", "proved_unbounded", "Extracted Move meets the contract for every uint64 A, B, n; ledger concurrency is outside scope"
		if status.Certificate != "" {
			r.Digests["vergo_certificate"] = status.Certificate
		}
	} else {
		if runErr == nil || status.Status != "unknown" || !strings.Contains(status.Diagnostics, "Proof.lean") {
			return r, fmt.Errorf("MoveWrap: expected algorithm proof failure, got %v: %s", runErr, tail(out))
		}
		model, err := command(ctx, fixture, vergo, append([]string{"emit"}, base...)...)
		if err != nil {
			return r, err
		}
		witness, err := os.ReadFile(refutation)
		if err != nil {
			return r, err
		}
		model = append(model, witness...)
		path := filepath.Join(scratch, "Refutation.lean")
		if err := os.WriteFile(path, model, 0600); err != nil {
			return r, err
		}
		audit, err := command(ctx, scratch, lean, path)
		if err != nil {
			return r, err
		}
		if !bytes.Contains(audit, []byte("'overflow_refuted' does not depend on any axioms")) {
			return r, fmt.Errorf("unexpected Lean axiom audit: %s", tail(audit))
		}
		r.ID, r.Tier, r.Claim = "lean_wrap", "refuted", "C1-M3 violates the uint64 Move contract; Lean checked model agreement and a concrete mismatch"
		r.Digests["refutation_source"] = fmt.Sprintf("%x", sha256.Sum256(model))
		r.Counterexample = json.RawMessage(`{"input":{"a":"1","b":"18446744073709551615","n":"1"},"observed":{"a":"0","b":"0","ok":true},"expected":{"a":"1","b":"18446744073709551615","ok":false}}`)
	}
	r.WallMS = time.Since(start).Milliseconds()
	return r, nil
}

func ledgerDomain(steps int) Domain {
	return Domain{InitialA: [2]int{1, 5}, InitialB: [2]int{0, 5}, TotalAtMost: 5, Amount: [2]int{1, 5}, RequestIDs: []int{0, 1}, MaxSteps: steps}
}

func simulate(ctx context.Context, scratch, spec, id, step, invariant, claim string, gate bool) (Result, error) {
	d := ledgerDomain(simSteps)
	d.Samples, d.Seed = samples, seed
	r := Result{ID: id, Engine: "quint/rust", Claim: claim, Domain: &d}
	args := []string{"run", spec, "--main=ledger", "--backend=rust", "--verbosity=2", "--max-samples=" + strconv.Itoa(samples), "--max-steps=" + strconv.Itoa(simSteps), "--seed=" + seed, "--step=" + step, "--invariant=" + invariant}
	trace := filepath.Join(scratch, id+".itf.json")
	if gate {
		args = append(append(args, "--witnesses"), witnesses...)
	} else {
		args = append(args, "--out-itf="+trace)
	}
	start := time.Now()
	b, err := command(ctx, scratch, "quint", args...)
	r.WallMS = time.Since(start).Milliseconds()
	if gate {
		if err != nil {
			return r, err
		}
		if !bytes.Contains(b, []byte("No violation found")) {
			return r, fmt.Errorf("%s: unrecognized simulation result: %s", id, tail(b))
		}
		seen := map[string]int{}
		for _, hit := range witnessLine.FindAllSubmatch(b, -1) {
			name, value, total := string(hit[1]), string(hit[2]), string(hit[3])
			count, err := strconv.Atoi(value)
			if err != nil || count > samples || total != strconv.Itoa(samples) {
				return r, fmt.Errorf("%s: malformed witness record for %s", id, name)
			}
			if _, dup := seen[name]; dup {
				return r, fmt.Errorf("%s: duplicate witness %s", id, name)
			}
			seen[name] = count
		}
		r.Tier, r.Status, r.Witnesses = "simulated", "no_violation", seen
		for _, w := range witnesses {
			count, ok := seen[w]
			if !ok {
				return r, fmt.Errorf("%s: missing witness record for %s", id, w)
			}
			if count == 0 {
				r.Tier = "vacuous_spec"
			}
		}
	} else {
		if err == nil || !bytes.Contains(b, []byte("Invariant violated")) {
			return r, fmt.Errorf("%s: expected %s violation: %v: %s", id, invariant, err, tail(b))
		}
		data, err := os.ReadFile(trace)
		if err != nil {
			return r, err
		}
		var itf struct {
			Meta   struct{ Status string } `json:"#meta"`
			Vars   []string                `json:"vars"`
			States []json.RawMessage       `json:"states"`
		}
		if err := json.Unmarshal(data, &itf); err != nil {
			return r, err
		}
		if itf.Meta.Status != "violation" || len(itf.States) < 2 {
			return r, fmt.Errorf("%s: no violation trace", id)
		}
		// Strip machine-specific ITF metadata; retain every state for diagnosis.
		r.Counterexample, err = json.Marshal(struct {
			Vars   []string          `json:"vars"`
			States []json.RawMessage `json:"states"`
		}{itf.Vars, itf.States})
		if err != nil {
			return r, err
		}
		r.Tier, r.Status = "refuted", invariant+"_violated"
	}
	return r, nil
}

// Let Quint start its own local server instead of reusing the shared default
// port. The port is released before the CLI binds it.
func apalacheEndpoint() (string, error) {
	ln, err := net.Listen("tcp4", "127.0.0.1:0")
	if err != nil {
		return "", err
	}
	return ln.Addr().String(), ln.Close()
}

func hashFiles(dst map[string]string, files map[string]string) error {
	for name, path := range files {
		f, err := os.Open(path)
		if err != nil {
			return fmt.Errorf("hash %s: %w", name, err)
		}
		h := sha256.New()
		_, err = io.Copy(h, f)
		f.Close()
		if err != nil {
			return fmt.Errorf("hash %s: %w", name, err)
		}
		dst[name] = fmt.Sprintf("%x", h.Sum(nil))
	}
	return nil
}

func command(ctx context.Context, dir, name string, args ...string) ([]byte, error) {
	return execute(ctx, dir, name, true, args...)
}

func execute(ctx context.Context, dir, name string, combined bool, args ...string) ([]byte, error) {
	ctx, cancel := context.WithTimeout(ctx, 2*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, name, args...)
	cmd.Dir = dir
	// Go modules for the fixture and Vergo are independent of any parent workspace.
	cmd.Env = append(cmd.Environ(), "GOWORK=off", "FORCE_COLOR=0")
	if combined {
		out, err := cmd.CombinedOutput()
		if err != nil {
			return out, fmt.Errorf("%s: %w: %s", filepath.Base(name), err, tail(out))
		}
		return out, nil
	}
	out, err := cmd.Output()
	if exit, ok := err.(*exec.ExitError); ok {
		err = fmt.Errorf("%s: %w: %s", filepath.Base(name), exit, tail(exit.Stderr))
	}
	return out, err
}

func tail(b []byte) string { return string(b[max(0, len(b)-1000):]) }
