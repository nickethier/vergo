package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

func (g *gen) recordWAL() error {
	dir := filepath.Join(g.root, "experiments/tour/wal-trial")
	var runs []Run
	amd, err := g.verifyRules(dir, "linux/amd64", "")
	if err != nil {
		return err
	}
	runs = append(runs, amd.run)
	i386, err := g.verifyRules(dir, "linux/386", "386")
	if err != nil {
		return err
	}
	runs = append(runs, i386.run)
	proved := allProved(amd.status) && allProved(i386.status) &&
		amd.status["RuleHeaderRoundTrip"] == "proved" && i386.status["RuleHeaderRoundTrip"] == "proved"
	choice := "outbox"
	if proved {
		choice = "wal"
	}
	g.bundle.WAL = WALTrial{Proved: proved, Choice: choice, Amd64: amd.status, I386: i386.status, Runs: runs}
	fmt.Printf("WAL trial: proved=%v choice=%s amd64=%v 386=%v\n", proved, choice, amd.status, i386.status)
	return nil
}

type ruleResult struct {
	run    Run
	status map[string]string
}

func (g *gen) verifyRules(dir, platform, goarch string) (ruleResult, error) {
	env := []string{"GOWORK=off"}
	if goarch != "" {
		env = append(env, "GOARCH="+goarch)
	}
	stdout, stderr, exit, err := runCmd(dir, env, g.vergo, "verify", "./...", "--json")
	if err != nil {
		return ruleResult{}, err
	}
	run := Run{Command: "vergo verify ./... --json", Platform: platform, Exit: exit, Stdout: stdout, Stderr: stderr, Want: "proved"}
	status := map[string]string{}
	var parsed struct {
		Result struct {
			Rules []struct {
				Name, Status string
			} `json:"rules"`
		} `json:"result"`
	}
	if err := json.Unmarshal([]byte(stdout), &parsed); err != nil {
		return ruleResult{}, fmt.Errorf("wal verify json: %w\n%s\n%s", err, stdout, stderr)
	}
	for _, r := range parsed.Result.Rules {
		status[r.Name] = r.Status
	}
	return ruleResult{run: run, status: status}, nil
}

func allProved(m map[string]string) bool {
	if len(m) == 0 {
		return false
	}
	for _, s := range m {
		if s != "proved" {
			return false
		}
	}
	return true
}

func (g *gen) recordRefund() error {
	fixed, err := gitShow(g.root, g.commit, "examples/rules/refund/pay.go")
	if err != nil {
		return err
	}
	rule, err := gitShow(g.root, g.commit, "examples/rules/refund/pay_test.go")
	if err != nil {
		return err
	}
	fixedText := string(fixed)
	if err := mustOnce(fixedText, "return refunded <= paid && amount <= paid-refunded", "refund fixed return"); err != nil {
		return err
	}
	wrapText := strings.Replace(fixedText, "return refunded <= paid && amount <= paid-refunded", "return refunded+amount <= paid", 1)

	fixedDir, err := os.MkdirTemp("", "tour-refund-fixed-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(fixedDir)
	if err := gitArchivePath(g.root, g.commit, "examples/rules/refund", fixedDir); err != nil {
		return err
	}
	wrapDir, err := os.MkdirTemp("", "tour-refund-wrap-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(wrapDir)
	if err := copyTree(fixedDir, wrapDir); err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(wrapDir, "pay.go"), []byte(wrapText), 0o644); err != nil {
		return err
	}

	wrapTests, err := g.goTest(wrapDir)
	if err != nil {
		return err
	}
	if wrapTests.Exit != 0 {
		return fmt.Errorf("wrapping refund tests failed; they should pass")
	}
	fixedTests, err := g.goTest(fixedDir)
	if err != nil {
		return err
	}
	if fixedTests.Exit != 0 {
		return fmt.Errorf("fixed refund tests failed")
	}
	wrapTry, err := g.vergoCmd(wrapDir, "try")
	if err != nil {
		return err
	}
	wrapTry.Want = "broken RuleCanRefund(paid=1, refunded=1, amount=18446744073709551615)"
	if wrapTry.Exit == 0 || !strings.Contains(wrapTry.Stdout, "paid=1, refunded=1, amount=18446744073709551615") {
		return fmt.Errorf("wrapping refund try did not report the documented counterexample:\n%s\n%s", wrapTry.Stdout, wrapTry.Stderr)
	}
	fixedVerify, err := g.vergoCmd(fixedDir, "verify", "./...")
	if err != nil {
		return err
	}
	fixedVerify.Want = "proved RuleCanRefund"
	if fixedVerify.Exit != 0 || !strings.Contains(fixedVerify.Stdout, "proved") {
		return fmt.Errorf("fixed refund verify failed:\n%s\n%s", fixedVerify.Stdout, fixedVerify.Stderr)
	}
	g.bundle.Refund = Refund{
		WrapSource: wrapText, FixedSource: fixedText, Rule: string(rule),
		WrapTry: wrapTry, FixedVerify: fixedVerify, WrapTests: wrapTests, FixedTests: fixedTests,
	}
	return nil
}

func (g *gen) goTest(dir string) (Run, error) {
	return g.goTestPkgEnv(dir, ".", []string{"GOWORK=off"})
}

func (g *gen) goTestPkg(dir, pkg string) (Run, error) {
	return g.goTestPkgEnv(dir, pkg, []string{"GOWORK="})
}

func (g *gen) goTestPkgEnv(dir, pkg string, env []string) (Run, error) {
	stdout, stderr, exit, err := runCmd(dir, env, "go", "test", pkg)
	if err != nil {
		return Run{}, err
	}
	return Run{Command: "go test " + pkg, Platform: g.platform, Exit: exit, Stdout: stdout, Stderr: stderr, Want: "pass"}, nil
}

func gitArchivePath(root, commit, prefix, dst string) error {
	tmp, err := os.MkdirTemp("", "tour-archive-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmp)
	if err := gitArchive(root, commit, tmp); err != nil {
		return err
	}
	return copyTree(filepath.Join(tmp, prefix), dst)
}

func (g *gen) recordPipeline() error {
	extract, err := g.vergoCmd(g.root, "extract", "-pkg", "./examples/distributed/fenced/kernel", "-func", "Accept", "-profile", "auto")
	if err != nil {
		return err
	}
	if extract.Exit != 0 {
		return fmt.Errorf("extract Accept failed: %s", extract.Stderr)
	}
	emit, err := g.vergoCmd(g.root, "emit", "-pkg", "./examples/distributed/fenced/kernel", "-func", "Accept", "-profile", "auto")
	if err != nil {
		return err
	}
	if emit.Exit != 0 {
		return fmt.Errorf("emit Accept failed: %s", emit.Stderr)
	}
	g.bundle.Pipeline = Pipeline{ExtractJSON: extract.Stdout, EmitLean: emit.Stdout, ExtractRun: extract, EmitRun: emit}
	return nil
}

func (g *gen) recordProofs() error {
	acceptC, err := gitShow(g.root, g.commit, "examples/distributed/fenced/kernel/verify/accept/Contract.lean")
	if err != nil {
		return err
	}
	nextC, err := gitShow(g.root, g.commit, "examples/distributed/fenced/kernel/verify/next/Contract.lean")
	if err != nil {
		return err
	}
	acceptP, err := gitShow(g.root, g.commit, "examples/distributed/fenced/kernel/verify/accept/Proof.lean")
	if err != nil {
		return err
	}
	kernel, err := gitShow(g.root, g.commit, "examples/distributed/fenced/kernel/kernel.go")
	if err != nil {
		return err
	}
	src := string(kernel)
	if err := mustOnce(src, "token >= high", "Accept mutant site"); err != nil {
		return err
	}
	if err := mustOnce(src, "\t\treturn epoch\n", "Next mutant site"); err != nil {
		return err
	}

	origAccept, err := g.proofCase("accept-original", "Accept", false, src, "fenced-accept")
	if err != nil {
		return err
	}
	origNext, err := g.proofCase("next-original", "Next", false, src, "fenced-next")
	if err != nil {
		return err
	}
	mutAcceptSrc := strings.Replace(src, "token >= high", "token <= high", 1)
	mutNextSrc := strings.Replace(src, "\t\treturn epoch\n", "\t\treturn epoch + 1\n", 1)
	mutAccept, err := g.proofCase("accept-mutant", "Accept", true, mutAcceptSrc, "fenced-accept")
	if err != nil {
		return err
	}
	mutNext, err := g.proofCase("next-mutant", "Next", true, mutNextSrc, "fenced-next")
	if err != nil {
		return err
	}
	g.bundle.Proofs = Proofs{
		AcceptContract: string(acceptC), NextContract: string(nextC), AcceptProof: string(acceptP),
		Cases: []ProofCase{origAccept, origNext, mutAccept, mutNext},
	}
	return nil
}

func (g *gen) proofCase(name, fn string, mutant bool, kernelSrc, target string) (ProofCase, error) {
	tree, err := os.MkdirTemp("", "tour-proof-"+name+"-")
	if err != nil {
		return ProofCase{}, err
	}
	defer os.RemoveAll(tree)
	if err := gitArchive(g.root, g.commit, tree); err != nil {
		return ProofCase{}, err
	}
	if mutant {
		if err := os.WriteFile(filepath.Join(tree, "examples/distributed/fenced/kernel/kernel.go"), []byte(kernelSrc), 0o644); err != nil {
			return ProofCase{}, err
		}
	}
	goTest, err := g.goTestPkg(tree, "./examples/distributed/fenced/kernel")
	if err != nil {
		return ProofCase{}, err
	}
	if mutant && goTest.Exit == 0 {
		return ProofCase{}, fmt.Errorf("%s: mutant passed Go tests", name)
	}
	if !mutant && goTest.Exit != 0 {
		return ProofCase{}, fmt.Errorf("%s: original Go tests failed: %s", name, goTest.Stderr)
	}
	stdout, stderr, exit, err := runCmd(tree, []string{"GOWORK="}, g.vergo, "verify", "--json", target)
	if err != nil {
		return ProofCase{}, err
	}
	verify := Run{Command: "vergo verify --json " + target, Platform: "linux/amd64,linux/386", Exit: exit, Stdout: stdout, Stderr: stderr}
	checks, err := parseChecks(stdout)
	if err != nil {
		return ProofCase{}, fmt.Errorf("%s: %w\n%s", name, err, stderr)
	}
	if err := expectProofs(name, mutant, fn, checks); err != nil {
		return ProofCase{}, err
	}
	changed := ""
	if mutant && fn == "Accept" {
		changed = "token <= high"
	}
	if mutant && fn == "Next" {
		changed = "return epoch + 1"
	}
	return ProofCase{Name: name, Func: fn, Mutant: mutant, Source: kernelSrc, Changed: changed, Checks: checks, GoTest: goTest, Verify: verify}, nil
}

// recordMissed records mutants that the kernel tests do not catch.
// Each case must pass go test and then fail vergo verify on both platforms.
func (g *gen) recordMissed() error {
	kernel, err := gitShow(g.root, g.commit, "examples/distributed/fenced/kernel/kernel.go")
	if err != nil {
		return err
	}
	src := string(kernel)
	acceptOld := "return token > 0 && token >= high"
	acceptNew := "return token > 0 && token >= high && !(token == 4 && high == 4)"
	nextOld := "\treturn epoch + 1\n"
	nextNew := "\tif epoch == 5 {\n\t\treturn epoch\n\t}\n\treturn epoch + 1\n"
	if err := mustOnce(src, acceptOld, "Accept missed-mutant site"); err != nil {
		return err
	}
	if err := mustOnce(src, nextOld, "Next missed-mutant site"); err != nil {
		return err
	}
	accept, err := g.missedCase("accept-missed", "Accept", strings.Replace(src, acceptOld, acceptNew, 1), acceptNew, "fenced-accept")
	if err != nil {
		return err
	}
	next, err := g.missedCase("next-missed", "Next", strings.Replace(src, nextOld, nextNew, 1), "if epoch == 5", "fenced-next")
	if err != nil {
		return err
	}
	kept := g.bundle.Proofs.Cases[:0]
	for _, c := range g.bundle.Proofs.Cases {
		if !c.Missed {
			kept = append(kept, c)
		}
	}
	g.bundle.Proofs.Cases = append(kept, accept, next)
	return nil
}

func (g *gen) missedCase(name, fn, kernelSrc, changed, target string) (ProofCase, error) {
	tree, err := os.MkdirTemp("", "tour-missed-"+name+"-")
	if err != nil {
		return ProofCase{}, err
	}
	defer os.RemoveAll(tree)
	if err := gitArchive(g.root, g.commit, tree); err != nil {
		return ProofCase{}, err
	}
	if err := os.WriteFile(filepath.Join(tree, "examples/distributed/fenced/kernel/kernel.go"), []byte(kernelSrc), 0o644); err != nil {
		return ProofCase{}, err
	}
	goTest, err := g.goTestPkg(tree, "./examples/distributed/fenced/kernel")
	if err != nil {
		return ProofCase{}, err
	}
	if goTest.Exit != 0 {
		return ProofCase{}, fmt.Errorf("%s: missed mutant failed Go tests: %s", name, goTest.Stdout+goTest.Stderr)
	}
	stdout, stderr, exit, err := runCmd(tree, []string{"GOWORK="}, g.vergo, "verify", "--json", target)
	if err != nil {
		return ProofCase{}, err
	}
	verify := Run{Command: "vergo verify --json " + target, Platform: "linux/amd64,linux/386", Exit: exit, Stdout: stdout, Stderr: stderr}
	checks, err := parseChecks(stdout)
	if err != nil {
		return ProofCase{}, fmt.Errorf("%s: %w\n%s", name, err, stderr)
	}
	if err := expectProofs(name, true, fn, checks); err != nil {
		return ProofCase{}, err
	}
	return ProofCase{Name: name, Func: fn, Mutant: true, Missed: true, Source: kernelSrc, Changed: changed, Checks: checks, GoTest: goTest, Verify: verify}, nil
}

func parseChecks(stdout string) ([]Check, error) {
	var parsed struct {
		Result struct {
			Checks []struct {
				Target, Platform, Status, Translation, Property string
			} `json:"checks"`
		} `json:"result"`
	}
	if err := json.Unmarshal([]byte(stdout), &parsed); err != nil {
		return nil, err
	}
	var out []Check
	for _, c := range parsed.Result.Checks {
		out = append(out, Check{Target: c.Target, Platform: c.Platform, Status: c.Status, Translation: c.Translation, Property: c.Property})
	}
	return out, nil
}

func expectProofs(name string, mutant bool, fn string, checks []Check) error {
	if len(checks) != 2 {
		return fmt.Errorf("%s: got %d checks, want 2", name, len(checks))
	}
	want := "model_proved"
	if mutant {
		want = "proof_error"
	}
	seen := map[string]bool{}
	for _, c := range checks {
		seen[c.Platform] = true
		if c.Status != want {
			return fmt.Errorf("%s %s: status %s, want %s", name, c.Platform, c.Status, want)
		}
		if !mutant && (c.Translation != "translation_validated" || c.Property != "model_proved") {
			return fmt.Errorf("%s %s: translation=%s property=%s", name, c.Platform, c.Translation, c.Property)
		}
	}
	if !seen["linux/amd64"] || !seen["linux/386"] {
		return fmt.Errorf("%s: missing a platform: %v", name, seen)
	}
	_ = fn
	return nil
}
