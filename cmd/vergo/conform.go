package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"

	"github.com/nickethier/vergo/internal/conform"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/manifest"
)

var errDivergence = errors.New("conformance check failed")

type sampleReport struct {
	HeapFirst *conform.HeapRecord `json:"heap_first,omitempty"`
	bounds    map[string]conform.Bounds
	Fuzz      *conform.FuzzReport `json:"fuzz,omitempty"`
	Oracle    *oracleReport       `json:"oracle,omitempty"`
	Target    string              `json:"target"`
	Platform  string              `json:"platform"`
	Status    string              `json:"status"`
	Requested int                 `json:"requested"`
	Attempts  int                 `json:"attempts"`
	Discarded map[string]int      `json:"discarded"`
	conform.Comparison
	Domain   *conform.DomainReport `json:"domain,omitempty"`
	Evidence conform.Evidence      `json:"evidence"`
	Artifact string                `json:"artifact,omitempty"`
	samplingProof
	Error string `json:"error,omitempty"`
}

type samplingProof struct {
	Translation string `json:"translation"`
	Property    string `json:"property"`
	Freshness   string `json:"freshness"`
	Scope       string `json:"proof_scope,omitempty"`
}

// Both sampling modes bind proof claims to the build and contract they ran.
func (pc plannedCheck) samplingStatus(root string, receipts *os.Root, e conform.Evidence) samplingProof {
	pc.readStatus(root, receipts)
	c := pc.check
	r := samplingProof{Translation: c.Translation, Property: c.Property, Freshness: c.Freshness}
	if c.Property == "model_proved" {
		if c.Inputs == nil || c.Inputs.BuildSHA256 != e.Build || c.Inputs.Files[pc.target.Contract] != e.Contract {
			r.Translation, r.Property, r.Freshness = "unknown", "unknown", "unknown"
		} else {
			r.Scope = modelScope
		}
	}
	return r
}

func conformModule(root string, args []string) (any, string, error) {
	f := flag.NewFlagSet("conform", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	target := f.String("target", "", "manifest target")
	fileFlag := func(name, usage string) *string {
		var value string
		f.Func(name, usage, func(path string) error {
			if path == "" || value != "" {
				return fmt.Errorf("expected one nonempty %s path", name)
			}
			value = path
			return nil
		})
		return &value
	}
	heap := fileFlag("heap", "module-relative explicit heap cases")
	oracle := fileFlag("oracle", "module-relative independent Lean oracle")
	samples := f.Int("samples", 1000, "samples per platform")
	seed := f.Uint64("seed", 42, "generator seed")
	domain := fileFlag("domain", "bounded input domain JSON")
	admit := fileFlag("admit", "trusted Lean admission module for -domain")
	fuzz := f.Duration("fuzz", 0, "native coverage exploration time per platform")
	traces := f.Int("traces", 0, "traces per platform")
	depth := f.Int("depth", 20, "steps per trace")
	if err := f.Parse(args); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if f.NArg() != 0 || *target == "" || *samples < 1 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["conform"]))
	}
	if *heap != "" && f.NFlag() != 2 {
		return nil, "", moduleError("invalid_arguments", errors.New("-heap accepts only -target and --json"))
	}
	if *admit != "" && *oracle != "" {
		return nil, "", moduleError("invalid_arguments", errors.New("-oracle already defines admission, omit -admit"))
	}
	var machine, single, explore bool
	f.Visit(func(opt *flag.Flag) {
		switch opt.Name {
		case "fuzz":
			single, explore = true, true
		case "traces", "depth":
			machine = true
		case "samples", "domain", "admit":
			single = true
		}
	})
	if explore && (*fuzz <= 0 || *fuzz > conform.MaxFuzzTime || *samples > conform.MaxFuzzAttempts) {
		return nil, "", moduleError("invalid_arguments", fmt.Errorf("-fuzz requires positive duration up to %s and at most %d attempts", conform.MaxFuzzTime, conform.MaxFuzzAttempts))
	}
	if machine && (single || *traces < 1 || *depth < 1) {
		return nil, "", moduleError("invalid_arguments", errors.New("machine sampling requires positive -traces and -depth and accepts only -target, -traces, -depth, -oracle and -seed with optional --json"))
	}
	file, err := manifest.Load(root)
	if err != nil {
		return nil, "", err
	}
	checks, err := verificationPlan(file, []string{*target})
	if err != nil {
		return nil, "", err
	}
	receipts, err := openReceipts(root, false)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return nil, "", err
	}
	if receipts != nil {
		defer receipts.Close()
	}
	if machine {
		return conformTraces(root, checks, receipts, *oracle, conform.TraceOptions{Traces: *traces, Depth: *depth, Seed: *seed})
	}
	var cases []conform.HeapCase
	if *heap != "" {
		cases, err = loadHeapCases(root, *heap)
		if err != nil {
			return nil, "", moduleError("invalid_arguments", err)
		}
		*samples = len(cases)
	}
	opts := conform.GenerateOptions{Samples: *samples, Seed: *seed}
	opts.Domain, err = loadDomain(root, *domain, *admit)
	if err != nil {
		return nil, "", err
	}
	var reports []sampleReport
	var human strings.Builder
	var incomplete, diverged bool
	for _, pc := range checks {
		c := pc.check
		r := sampleReport{Target: c.Target, Platform: c.Platform, Requested: *samples, Status: "incomplete"}

		if explore {
			r.Fuzz = &conform.FuzzReport{Budget: *fuzz}
		}
		if *oracle != "" {
			r.Oracle = &oracleReport{Path: *oracle, ProofLink: "missing", Refinement: "unchecked", Status: "incomplete"}
		}
		var runErr error
		if *heap != "" {
			runErr = sampleHeap(root, pc, cases, &r)
		} else {
			runErr = sampleTarget(root, pc, opts, &r)
		}
		r.samplingProof = pc.samplingStatus(root, receipts, r.Evidence)
		switch {
		case runErr != nil:
			r.Error = relativeDiagnostic(root, runErr.Error())
			incomplete = true
		case r.Compared != r.Requested:
			r.Error = fmt.Sprintf("incomplete comparisons (%d rejected, %d exhausted)", r.Rejected, r.Exhausted)
			incomplete = true
		case r.Mismatched > 0:
			r.Status = "diverged"
			diverged = true
		case r.Oracle != nil && r.Oracle.Failed():
			r.Status = "oracle_violation"
			diverged = true
		default:
			r.Status = "passed"
		}
		reports = append(reports, r)
		fmt.Fprintf(&human, "%s %s: %s, %d/%d compared, %d mismatches", r.Target, r.Platform, r.Status, r.Compared, r.Requested, r.Mismatched)
		if *heap == "" {
			fmt.Fprintf(&human, ", seed %d", *seed)
		}
		fmt.Fprintf(&human, ", translation %s, proof %s (%s)\n", r.Translation, r.Property, r.Freshness)
		if r.HeapFirst != nil {
			fmt.Fprintf(&human, "  heap case %q differs\n", r.HeapFirst.Case.ID)
		}
		if *heap != "" && r.Artifact != "" {
			fmt.Fprintf(&human, "  artifact %s\n", r.Artifact)
		}
		if r.Oracle != nil {
			r.Oracle.summary(&human)
		}
		if f := r.Fuzz; f != nil {
			fmt.Fprintf(&human, "  %s: %d blocks, %d seeds + %d new cases, %.1f executions/s, time limit reached=%t, corpus %s\n", f.Instrumentation, f.Blocks, f.SeedCorpus, f.Growth, f.PerSecond, f.TimedOut, f.Artifact)
		}
		if d := r.Domain; d != nil {
			fmt.Fprintf(&human, "  bounded domain: %d/%s attempted, truncated=%t, subset=%t, %d admitted\n", r.Attempts, d.Size, d.Truncated, d.Subset, r.Requested)
			for _, h := range d.Guards {
				fmt.Fprintf(&human, "  %s %s %s %s: true %d, false %d\n", h.Source, h.Left, h.Op, h.Right, h.True, h.False)
			}
		}
		if r.PanicStatusOnly > 0 {
			fmt.Fprintf(&human, "  %d panic comparisons checked status only\n", r.PanicStatusOnly)
		}
		if r.First != nil {
			fmt.Fprintf(&human, "  case %s differs at %s, artifact %s\n", r.First.Case.ID, r.Path, r.Artifact)
		}
		if r.Error != "" {
			fmt.Fprintf(&human, "  %s\n", r.Error)
		}
	}
	var resultErr error
	if incomplete {
		resultErr = moduleError("incomplete", errors.New("native conformance incomplete"))
	} else if diverged {
		resultErr = errDivergence
	}
	return reports, human.String(), resultErr
}

// Fingerprint source and contract without requiring a proof to exist.
func sampleEvidence(root string, pc plannedCheck) (conform.Evidence, error) {
	b, err := evidence.CollectFor(root, pc.target.Package, pc.platform())
	if err != nil {
		return conform.Evidence{}, err
	}
	if len(b.Targets) != 1 || b.GOOS+"/"+b.GOARCH != pc.check.Platform {
		return conform.Evidence{}, errors.New("unexpected native build context")
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return conform.Evidence{}, err
	}
	defer dir.Close()
	contract, err := hashRootFile(dir, pc.target.Contract)
	return conform.Evidence{Build: b.Digest, Contract: contract}, err
}

func (pc plannedCheck) loadFunction(root string) (*core.Program, error) {
	roots, err := core.LoadRootsFor(root, pc.target.Package, []string{pc.target.Func}, pc.platform())
	if err != nil {
		return nil, err
	}
	return roots[0], nil
}

const sampleFuel = 10000

func sampleTarget(root string, pc plannedCheck, opts conform.GenerateOptions, r *sampleReport) error {
	r.Evidence.Seed = opts.Seed
	r.Evidence.Generator = conform.GeneratorVersion
	t := pc.target
	if t.Profile != "auto" || len(t.Machine) > 0 {
		return errors.New("conform requires an auto single-function target")
	}
	before, err := sampleEvidence(root, pc)
	r.Evidence.Build, r.Evidence.Contract = before.Build, before.Contract
	if err != nil {
		return err
	}
	p, err := pc.loadFunction(root)
	if err != nil {
		return err
	}
	plan, err := conform.NewPlan(t, pc.check.Platform, p)
	if err != nil {
		return err
	}
	ctx := context.Background()
	if r.Oracle != nil {
		if err := r.Oracle.load(root); err != nil {
			return err
		}
	}
	var b conform.Batch
	if opts.Domain != nil {
		r.bounds = opts.Domain.Bounds
	}
	switch {
	case r.Fuzz != nil:
		var admission string
		if r.Oracle != nil {
			admission = r.Oracle.source
		}
		b, err = conform.Fuzz(ctx, root, plan, p, opts, admission, r.Fuzz)
		r.Requested = len(b.Cases)
	case opts.Domain != nil:
		domain := *opts.Domain
		if r.Oracle != nil {
			domain.Admission = r.Oracle.source
		}
		var report conform.DomainReport
		b, report, err = conform.GenerateDomain(ctx, plan, p, domain, opts.Samples)
		r.Domain = &report
		r.Requested = len(b.Cases)
	case r.Oracle != nil:
		b, err = conform.GenerateAdmitted(ctx, plan, opts, r.Oracle.source)
	default:
		b, err = conform.Generate(plan, opts)
	}
	r.Attempts, r.Discarded = b.Attempts, b.Discarded
	if err != nil {
		return err
	}
	lean, model, err := conform.RunLean(ctx, plan, p, b.Cases, sampleFuel)
	r.Evidence.Model = model
	if err != nil {
		return err
	}
	native, err := conform.RunNative(ctx, root, plan, p, b.Cases)
	if err != nil {
		return err
	}
	after, err := sampleEvidence(root, pc)
	if err != nil {
		return err
	}
	if before != after {
		return errors.New("build or contract changed while sampling")
	}
	if err := recordComparison(root, plan, b.Cases, lean, native, r); err != nil {
		return err
	}
	if r.Oracle != nil {
		return r.Oracle.check(ctx, plan, b.Cases, lean, native)
	}
	return nil
}

func recordComparison(root string, plan conform.Plan, cases []conform.Case, lean, native []conform.Observation, r *sampleReport) error {
	var err error
	r.Comparison, err = plan.Compare(cases, lean, native)
	if err != nil {
		return err
	}
	a := conform.Artifact{Version: conform.Version, Plan: plan, Evidence: r.Evidence, Bounds: r.bounds}
	if r.Domain != nil {
		a.AdmissionSHA256 = r.Domain.AdmissionSHA256
	}
	if r.Oracle != nil {
		a.AdmissionSHA256 = r.Oracle.SHA256
	}
	if r.Fuzz != nil {
		a.AdmissionSHA256 = r.Fuzz.AdmissionSHA256
		a.Records, err = plan.CorpusRecords(cases, lean, native, r.Fuzz.Corpus)
		if err != nil {
			return err
		}
		r.Fuzz.Artifact, err = saveArtifact(root, "corpus-", a)
		if err != nil {
			return err
		}
	}
	if r.First == nil {
		return nil
	}
	a.Records = []conform.Record{*r.First}
	r.Artifact, err = saveMismatch(root, a)
	return err
}

func saveMismatch(root string, a any) (string, error) { return saveArtifact(root, "failure-", a) }

func saveArtifact(root, prefix string, a any) (string, error) {
	dir, err := os.OpenRoot(root)
	if err != nil {
		return "", err
	}
	defer dir.Close()
	const folder = ".vergo/conformance"
	if err := dir.MkdirAll(folder, 0700); err != nil {
		return "", err
	}
	data, err := json.MarshalIndent(a, "", "  ")
	if err != nil {
		return "", err
	}
	name := filepath.Join(folder, prefix+digest(data)+".json")
	f, err := dir.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0600)
	if errors.Is(err, os.ErrExist) {
		if sum, e := hashRootFile(dir, name); e == nil && sum == digest(data) {
			return name, nil
		}
	}
	if err != nil {
		return "", err
	}
	_, err = f.Write(data)
	if err = errors.Join(err, f.Close()); err != nil {
		return "", err
	}
	return name, nil
}
