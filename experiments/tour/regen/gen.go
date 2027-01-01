package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"time"
)

type gen struct {
	root, commit, out, vergo, platform, repo string
	bundle                                   Bundle
}

func (g *gen) run() error {
	g.lookPath()
	g.platform = runtime.GOOS + "/" + runtime.GOARCH
	pin, err := readPin(filepath.Join(g.root, "experiments/tour/pin.json"))
	if err != nil {
		return err
	}
	g.repo = pin.Repo
	if pin.Commit != g.commit {
		return fmt.Errorf("pin.json commit %s does not match -commit %s", pin.Commit, g.commit)
	}
	if err := g.ensureCommit(); err != nil {
		return err
	}
	if g.vergo == "" {
		bin := filepath.Join(os.TempDir(), "vergo-tour-bin")
		_, stderr, exit, err := runCmd(g.root, []string{"GOWORK="}, "go", "build", "-o", bin, "./cmd/vergo")
		if err != nil {
			return err
		}
		if exit != 0 {
			return fmt.Errorf("go build vergo: %s", stderr)
		}
		g.vergo = bin
	}
	if err := os.MkdirAll(g.out, 0o755); err != nil {
		return err
	}

	if err := g.recordWAL(); err != nil {
		return err
	}
	if err := g.recordRefund(); err != nil {
		return err
	}
	if err := g.recordPipeline(); err != nil {
		return err
	}
	if err := g.recordProofs(); err != nil {
		return err
	}
	if err := g.recordMissed(); err != nil {
		return err
	}
	if err := g.recordMessages(); err != nil {
		return err
	}
	if err := g.recordChecker(); err != nil {
		return err
	}
	if err := g.recordNTrack(); err != nil {
		return err
	}
	if err := g.recordGuarantees(); err != nil {
		return err
	}
	if err := g.recordExcerpts(); err != nil {
		return err
	}
	if err := g.vendorChecker(); err != nil {
		return err
	}

	g.bundle.Commit = g.commit
	g.bundle.Repo = g.repo
	g.bundle.GeneratedAt = time.Now().UTC().Format(time.RFC3339)
	g.bundle.Tools = map[string]string{
		"go":     runtime.Version(),
		"lean":   toolVersion("lean", "--version"),
		"quint":  toolVersion("quint", "--version"),
		"vergo":  strings.TrimSpace(mustOut(g.vergo, "version")),
		"osarch": g.platform,
	}
	raw, err := json.MarshalIndent(g.bundle, "", "  ")
	if err != nil {
		return err
	}
	if err := writeFile(filepath.Join(g.out, "bundle.json"), append(raw, '\n')); err != nil {
		return err
	}
	fmt.Printf("wrote %s at commit %s\n", filepath.Join(g.out, "bundle.json"), g.commit)
	if err := writeGuideCorpus(g.root, g.commit, g.out); err != nil {
		return err
	}
	fmt.Printf("wrote %s\n", filepath.Join(g.out, "guide-corpus.json"))
	return nil
}

func (g *gen) ensureCommit() error {
	_, stderr, exit, err := runCmd(g.root, nil, "git", "cat-file", "-e", g.commit+"^{commit}")
	if err != nil {
		return err
	}
	if exit != 0 {
		return fmt.Errorf("pinned commit %s is not in this checkout: %s", g.commit, stderr)
	}
	files := []string{
		"examples/distributed/fenced/kernel/kernel.go",
		"examples/distributed/fenced/lease.go",
		"examples/rules/refund/pay.go",
		"docs/guarantees.md",
		"internal/certificate/check.go",
		"internal/logic/logic.go",
	}
	for _, f := range files {
		want, err := gitShow(g.root, g.commit, f)
		if err != nil {
			return err
		}
		got, err := os.ReadFile(filepath.Join(g.root, f))
		if err != nil {
			return err
		}
		if string(want) != string(got) {
			return fmt.Errorf("%s differs from pinned commit %s", f, g.commit)
		}
	}
	return nil
}

func readPin(path string) (pinFile, error) {
	var p pinFile
	b, err := os.ReadFile(path)
	if err != nil {
		return p, err
	}
	return p, json.Unmarshal(b, &p)
}

func toolVersion(name string, args ...string) string {
	out, _, _, err := runCmd("", nil, name, args...)
	if err != nil {
		return err.Error()
	}
	return strings.TrimSpace(out)
}

func mustOut(name string, args ...string) string {
	out, _, _, _ := runCmd("", nil, name, args...)
	return out
}
