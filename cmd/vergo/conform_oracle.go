package main

import (
	"context"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/nickethier/vergo/internal/conform"
)

type oracleReport struct {
	Path       string `json:"path"`
	SHA256     string `json:"sha256,omitempty"`
	ProofLink  string `json:"proof_link"`
	Refinement string `json:"refinement"`
	Status     string `json:"status"`
	conform.OracleResult
	source string
}

func (o *oracleReport) load(root string) error {
	if filepath.Ext(o.Path) != ".lean" || !filepath.IsLocal(o.Path) {
		return fmt.Errorf("expected module-relative .lean oracle")
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return err
	}
	defer dir.Close()
	info, err := dir.Stat(o.Path)
	if err != nil {
		return err
	}
	if !info.Mode().IsRegular() {
		return fmt.Errorf("oracle must be a regular file")
	}
	b, err := dir.ReadFile(o.Path)
	if err != nil {
		return err
	}
	o.SHA256 = digest(b)
	o.source = string(b)
	return nil
}

func (o *oracleReport) check(ctx context.Context, plan conform.Plan, cases []conform.Case, lean, native []conform.Observation) error {
	verdict, err := plan.CheckOracle(ctx, o.source, cases, lean, native)
	if err != nil {
		return err
	}
	o.OracleResult = verdict
	if o.Checked == len(cases) {
		o.Status = "passed"
		if o.Failed() {
			o.Status = "violated"
		}
	}
	return nil
}

func (o *oracleReport) summary(w io.Writer) {
	fmt.Fprintf(w, "  oracle %s: %s, %d checked, %d Lean violations, %d Go violations, %d shared, proof link %s, refinement %s\n", o.Path, o.Status, o.Checked, o.LeanViolations, o.GoViolations, o.SharedViolations, o.ProofLink, o.Refinement)
	if o.First != nil {
		fmt.Fprintf(w, "  first oracle violation at case %s (%s), inputs %v\n", o.First.Case.ID, o.FirstBackend, o.First.Case.Inputs)
	}
}
