// Regen records a tour bundle from one pinned vergo commit.
// Run from experiments/tour with GOWORK=off:
//
//	GOWORK=off go run ./regen -commit d1caf0091a11dda349a89ec8eedfdfc928aab7af
package main

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"path/filepath"
	"runtime"
)

func main() {
	commit := flag.String("commit", "", "full vergo commit SHA to pin")
	vergoBin := flag.String("vergo", "", "vergo binary (default: build from the pinned tree)")
	out := flag.String("out", "", "bundle output directory (default: artifact/data)")
	missedOnly := flag.Bool("missed", false, "record only the test-passing mutants into an existing bundle")
	corpusOnly := flag.Bool("corpus", false, "rebuild only data/guide-corpus.json")
	flag.Parse()
	if *corpusOnly {
		root, err := repoRoot()
		if err != nil {
			fmt.Fprintf(os.Stderr, "regen: %v\n", err)
			os.Exit(1)
		}
		commit := *commit
		if commit == "" {
			pin, err := readPin(filepath.Join(root, "experiments/tour/pin.json"))
			if err != nil {
				fmt.Fprintf(os.Stderr, "regen: %v\n", err)
				os.Exit(1)
			}
			commit = pin.Commit
		}
		out := *out
		if out == "" {
			out = filepath.Join(root, "experiments/tour/artifact/data")
		}
		if err := writeGuideCorpus(root, commit, out); err != nil {
			fmt.Fprintf(os.Stderr, "regen: %v\n", err)
			os.Exit(1)
		}
		return
	}
	if *missedOnly {
		if err := runMissed(*commit, *vergoBin, *out); err != nil {
			fmt.Fprintf(os.Stderr, "regen: %v\n", err)
			os.Exit(1)
		}
		return
	}
	if err := run(*commit, *vergoBin, *out); err != nil {
		fmt.Fprintf(os.Stderr, "regen: %v\n", err)
		os.Exit(1)
	}
}

func runMissed(commit, vergoBin, out string) error {
	root, err := repoRoot()
	if err != nil {
		return err
	}
	if commit == "" {
		pin, err := readPin(filepath.Join(root, "experiments/tour/pin.json"))
		if err != nil {
			return err
		}
		commit = pin.Commit
	}
	if out == "" {
		out = filepath.Join(root, "experiments/tour/artifact/data")
	}
	if vergoBin == "" {
		return fmt.Errorf("-missed requires -vergo")
	}
	raw, err := os.ReadFile(filepath.Join(out, "bundle.json"))
	if err != nil {
		return err
	}
	g := &gen{root: root, commit: commit, out: out, vergo: vergoBin}
	g.lookPath()
	g.platform = runtime.GOOS + "/" + runtime.GOARCH
	if err := json.Unmarshal(raw, &g.bundle); err != nil {
		return err
	}
	if err := g.recordMissed(); err != nil {
		return err
	}
	encoded, err := json.MarshalIndent(g.bundle, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(out, "bundle.json"), append(encoded, '\n'), 0o644)
}

func run(commit, vergoBin, out string) error {
	root, err := repoRoot()
	if err != nil {
		return err
	}
	if commit == "" {
		pin, err := readPin(filepath.Join(root, "experiments/tour/pin.json"))
		if err != nil {
			return err
		}
		commit = pin.Commit
	}
	if len(commit) != 40 {
		return fmt.Errorf("commit must be a full 40-character SHA")
	}
	if out == "" {
		out = filepath.Join(root, "experiments/tour/artifact/data")
	}
	g := &gen{root: root, commit: commit, out: out, vergo: vergoBin}
	return g.run()
}
