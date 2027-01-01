// Regen records a tour bundle from one pinned vergo commit.
// Run from experiments/tour with GOWORK=off:
//
//	GOWORK=off go run ./regen -commit c56e0d931c949cf555847e02177ef063d26da13f
package main

import (
	"flag"
	"fmt"
	"os"
	"path/filepath"
)

func main() {
	commit := flag.String("commit", "", "full vergo commit SHA to pin")
	vergoBin := flag.String("vergo", "", "vergo binary (default: build from the pinned tree)")
	out := flag.String("out", "", "bundle output directory (default: artifact/data)")
	flag.Parse()
	if err := run(*commit, *vergoBin, *out); err != nil {
		fmt.Fprintf(os.Stderr, "regen: %v\n", err)
		os.Exit(1)
	}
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
