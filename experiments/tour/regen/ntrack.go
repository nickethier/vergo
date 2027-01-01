package main

import (
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"time"
)

var ntrack = []PRStatus{
	{Stage: "N0", Number: 452, Summary: "Measures which rules the native checker can handle today, as a baseline."},
	{Stage: "Shared N1/N2 contracts", Number: 453, Summary: "Defines shared wire formats for the new proof steps that N1 and N2 add."},
	{Stage: "N1", Number: 455, Summary: "Handles signed and unsigned integers of every Go width, conversions, multiplication and bitwise operations."},
	{Stage: "N2", Number: 454, Summary: "Adds checked equality reasoning, such as (x + 0) - y == x - y."},
	{Stage: "Shared contracts", Number: 456, Summary: "Frames proof data for branch, bit-vector and storage checks."},
	{Stage: "N3", Number: 457, Summary: "Checks branches, guards and arithmetic bounds, such as Max and a guarded add."},
	{Stage: "N4", Number: 461, Summary: "Decides finite scalar goals with checked bit-vector proofs."},
	{Stage: "N5", Number: 460, Summary: "Handles structs, slices and storage, with checks for nil, bounds and aliases."},
	{Stage: "N6", Number: 463, Summary: "Checks loops by induction, for sum and membership."},
	{Stage: "N7", Number: 465, Summary: "Adds vergo prove with a choice of native, lean, both and replay policies."},
	{Stage: "N8", Number: 466, Summary: "Reuses source analysis so repeated editor checks are faster."},
}

var modular = []PRStatus{
	{Stage: "MC0", Number: 439, Summary: "Defines modular contract bindings and shared quota fixtures."},
	{Stage: "MC1", Number: 459, Summary: "Discovers typed external contracts and lowers scalar predicates."},
	{Stage: "MC2", Number: 462, Summary: "Validates guarded inline contracts and measures compiler impact."},
	{Stage: "MC3", Number: 464, Summary: "Inventories selected direct callers and reconciles lowered occurrences."},
	{Stage: "MC4", Number: 467, Summary: "Generates and audits scalar implementation obligations."},
	{Stage: "MC5", Number: 468, Summary: "Checks reached calls and confirms violations with native Go."},
	{Stage: "MC6", Number: 469, Summary: "Composes acyclic scalar guarantees with audited Lean specialization."},
	{Stage: "MC7", Number: 470, Summary: "Exposes opt-in contract status, replay and verification."},
	{Stage: "MC8", Number: 471, Summary: "Rechecks cached modular candidates against regenerated plans."},
	{Stage: "MC9a", Number: 472, Summary: "Checks ordered Go operation safety separately from contracts."},
	{Stage: "MC9b", Number: 474, Summary: "Binds local range checks and versioned storage to reviewed native models."},
	{Stage: "MC10", Number: 473, Summary: "Suggests path-sensitive preconditions without altering verification."},
}

func (g *gen) recordNTrack() error {
	checked := time.Now().UTC().Format(time.RFC3339)
	stages, err := refreshPRs(ntrack)
	if err != nil {
		return err
	}
	mc, err := refreshPRs(modular)
	if err != nil {
		return err
	}
	g.bundle.NTrack = NTrack{CheckedAt: checked, Stages: stages}
	g.bundle.Contracts = mc
	return nil
}

func refreshPRs(in []PRStatus) ([]PRStatus, error) {
	client := &http.Client{Timeout: 30 * time.Second}
	var out []PRStatus
	for _, s := range in {
		url := fmt.Sprintf("https://api.github.com/repos/nickethier/vergo/pulls/%d", s.Number)
		req, err := http.NewRequest(http.MethodGet, url, nil)
		if err != nil {
			return nil, err
		}
		req.Header.Set("Accept", "application/vnd.github+json")
		req.Header.Set("User-Agent", "vergo-tour-regen")
		resp, err := client.Do(req)
		if err != nil {
			return nil, err
		}
		body, err := io.ReadAll(resp.Body)
		resp.Body.Close()
		if err != nil {
			return nil, err
		}
		if resp.StatusCode != 200 {
			return nil, fmt.Errorf("GitHub PR %d: HTTP %d: %s", s.Number, resp.StatusCode, body)
		}
		var pr struct {
			Title   string `json:"title"`
			State   string `json:"state"`
			HTMLURL string `json:"html_url"`
			Merged  bool   `json:"merged"`
		}
		if err := json.Unmarshal(body, &pr); err != nil {
			return nil, err
		}
		state := pr.State
		if pr.Merged {
			state = "merged"
		} else if state == "open" {
			state = "open PR"
		}
		s.Title = pr.Title
		s.State = state
		s.URL = pr.HTMLURL
		s.Live = false
		out = append(out, s)
	}
	return out, nil
}

func (g *gen) recordGuarantees() error {
	b, err := gitShow(g.root, g.commit, "docs/guarantees.md")
	if err != nil {
		return err
	}
	g.bundle.Guarantees = string(b)
	return nil
}
