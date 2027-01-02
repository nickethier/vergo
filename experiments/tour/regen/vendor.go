package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"path/filepath"
	"strings"
)

func (g *gen) recordExcerpts() error {
	specs := []excerptSpec{
		{ID: "kernel", File: "examples/distributed/fenced/kernel/kernel.go", Start: "package kernel", End: ""},
		{ID: "accept", File: "examples/distributed/fenced/kernel/kernel.go", Start: "// Accept admits", End: "func Accept(token, high uint64) bool {\n\treturn token > 0 && token >= high\n}", EndIncl: true},
		{ID: "next", File: "examples/distributed/fenced/kernel/kernel.go", Start: "// Next advances", End: "func Next(epoch uint64) uint64 {\n\tif epoch == math.MaxUint64 {\n\t\treturn epoch\n\t}\n\treturn epoch + 1\n}", EndIncl: true},
		{ID: "protect", File: "examples/distributed/fenced/lease.go", Start: "// Protect serializes writes.", End: "// Client retains", EndIncl: false},
		{ID: "issue-next", File: "examples/distributed/fenced/lease.go", Start: "\t\t\tnext := kernel.Next(l.Epoch)", End: "\t\t\tnext := kernel.Next(l.Epoch)", EndIncl: true},
		{ID: "protect-accept", File: "examples/distributed/fenced/lease.go", Start: "\t\tif kernel.Accept(token, r.High) {", End: "\t\tif kernel.Accept(token, r.High) {", EndIncl: true},
		{ID: "accepts", File: "specs/fencing.qnt", Start: "  pure def accepts(highest: int, token: int): bool =", End: "  pure def fence(highest: int, token: int): int =", EndIncl: false},
		{ID: "refund-fixed", File: "examples/rules/refund/pay.go", Start: "package pay", End: ""},
		{ID: "refund-rule", File: "examples/rules/refund/pay_test.go", Start: "// A refund never exceeds", End: ""},
		{ID: "accept-contract", File: "examples/distributed/fenced/kernel/verify/accept/Contract.lean", Start: "import Model", End: ""},
		{ID: "next-contract", File: "examples/distributed/fenced/kernel/verify/next/Contract.lean", Start: "import Model", End: ""},
		{ID: "accept-proof", File: "examples/distributed/fenced/kernel/verify/accept/Proof.lean", Start: "import Contract", End: ""},
		{ID: "add64", File: "internal/proofbench/testdata/scalar/scalar.go", Start: "func Add64", End: "func Add64(x, y uint64) uint64 { return x + y }", EndIncl: true},
		{ID: "rule-inverse64", File: "internal/proofbench/testdata/scalar/scalar_test.go", Start: "func RuleInverse64", End: "func RuleInverse64(x, y uint64) bool { return Add64(x, y)-y == x }", EndIncl: true},
	}
	ex, err := excerptAll(g.root, g.commit, g.repo, specs)
	if err != nil {
		return err
	}
	wal, err := os.ReadFile(filepath.Join(g.root, "experiments/tour/wal-trial/header.go"))
	if err != nil {
		return err
	}
	sum := sha256.Sum256(wal)
	ex = append(ex, Excerpt{
		ID: "wal-header", File: "experiments/tour/wal-trial/header.go",
		StartLine: 1, EndLine: 1 + strings.Count(strings.TrimRight(string(wal), "\n"), "\n"),
		Commit: g.commit, FileSHA256: hex.EncodeToString(sum[:]),
		Text: string(wal),
	})
	g.bundle.Excerpts = ex
	return nil
}

func (g *gen) vendorChecker() error {
	dstRoot := filepath.Join(g.root, "experiments/tour/artifact")
	type item struct{ src, dst, rewriteFrom, rewriteTo string }
	var files []item
	add := func(srcDir, dstDir string) error {
		entries, err := os.ReadDir(filepath.Join(g.root, srcDir))
		if err != nil {
			return err
		}
		for _, e := range entries {
			if e.IsDir() || !strings.HasSuffix(e.Name(), ".go") || strings.HasSuffix(e.Name(), "_test.go") {
				continue
			}
			files = append(files, item{src: filepath.Join(srcDir, e.Name()), dst: filepath.Join(dstDir, e.Name())})
		}
		return nil
	}
	if err := add("internal/certificate", "certificate"); err != nil {
		return err
	}
	if err := add("internal/certificate/format", "certificate/format"); err != nil {
		return err
	}
	if err := add("internal/logic", "logic"); err != nil {
		return err
	}
	if err := add("internal/proofpath", "proofpath"); err != nil {
		return err
	}
	if err := add("internal/bitproof", "bitproof"); err != nil {
		return err
	}
	if err := add("internal/branch", "branch"); err != nil {
		return err
	}
	if err := add("examples/distributed/fenced", "fenced"); err != nil {
		return err
	}
	if err := add("examples/distributed/fenced/kernel", "fenced/kernel"); err != nil {
		return err
	}
	repls := [][2]string{
		{"github.com/nickethier/vergo/internal/certificate/format", "github.com/nickethier/vergo/experiments/tour/artifact/certificate/format"},
		{"github.com/nickethier/vergo/internal/certificate", "github.com/nickethier/vergo/experiments/tour/artifact/certificate"},
		{"github.com/nickethier/vergo/internal/logic", "github.com/nickethier/vergo/experiments/tour/artifact/logic"},
		{"github.com/nickethier/vergo/internal/proofpath", "github.com/nickethier/vergo/experiments/tour/artifact/proofpath"},
		{"github.com/nickethier/vergo/internal/bitproof", "github.com/nickethier/vergo/experiments/tour/artifact/bitproof"},
		{"github.com/nickethier/vergo/internal/branch", "github.com/nickethier/vergo/experiments/tour/artifact/branch"},
		{"github.com/nickethier/vergo/examples/distributed/fenced/kernel", "github.com/nickethier/vergo/experiments/tour/artifact/fenced/kernel"},
	}
	var manifest []VendorFile
	for _, f := range files {
		body, err := gitShow(g.root, g.commit, f.src)
		if err != nil {
			return err
		}
		text := string(body)
		for _, r := range repls {
			text = strings.ReplaceAll(text, r[0], r[1])
		}
		if strings.Contains(text, "github.com/nickethier/vergo/internal/") {
			return fmt.Errorf("vendor %s still imports an internal package", f.src)
		}
		sum := sha256.Sum256(body)
		if err := writeFile(filepath.Join(dstRoot, f.dst), []byte(text)); err != nil {
			return err
		}
		manifest = append(manifest, VendorFile{Path: f.dst, SHA256: hex.EncodeToString(sum[:]), Source: f.src})
	}
	g.bundle.Vendor = manifest
	raw := ""
	for _, m := range manifest {
		raw += fmt.Sprintf("%s  %s  %s\n", m.SHA256, m.Source, m.Path)
	}
	return writeFile(filepath.Join(dstRoot, "vendor-manifest.txt"), []byte(raw))
}
