package main

import (
	"encoding/json"
	"fmt"
	"slices"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/pkg/shared/conformance"
	"github.com/nickethier/vergo/pkg/shared/quint"
)

// The full evidence for a check is mostly digests. Verify and status show only
// what a person or an agent acts on: the outcome, why it failed and what to
// run next. The receipt keeps the rest, and --full prints it.

const (
	maxDiagnostics = 3
	maxGoals       = 3
	maxText        = 2000
	maxErrorLines  = 12
)

// proofDiagnostic is a Lean message at its position in an authored file.
// Generated is set when the position is in a generated module instead.
type proofDiagnostic struct {
	File      string           `json:"file"`
	Line      int              `json:"line"`
	Column    int              `json:"column"`
	Generated bool             `json:"generated,omitempty"`
	Message   string           `json:"message"`
	Goals     []check.LeanGoal `json:"goals,omitempty"`
}

type checkWarning struct {
	Code    string `json:"code"`
	Message string `json:"message"`
}

func (c verificationCheck) subject() string {
	if c.Function != "" {
		return c.Function
	}
	return strings.Join(c.Machine, ", ")
}

// annotate derives the readable parts of a Lean check from its report, so a
// fresh run and a stored receipt always agree.
func (c *verificationCheck) annotate() {
	var e engineResult
	if !isLeanEngine(c.Engine) || c.Freshness != "fresh" || json.Unmarshal(c.Report, &e) != nil {
		return
	}
	c.Assumptions = assumptionLines(nil, e.ModelAssumptions)
	if e.Interfaces != nil {
		for _, root := range e.Interfaces.Functions {
			if note := guardScope(root); note != "" {
				c.Assumptions = append(c.Assumptions, note)
			}
		}
	}
	if c.passes() {
		c.Warnings = ruleWarnings(e.RuleCheck, c.subject())
		return
	}
	for _, d := range e.Diagnostics {
		if d.Severity == "error" && len(c.Diagnostics) < maxDiagnostics {
			c.Diagnostics = append(c.Diagnostics, briefDiagnostic(d))
		}
	}
}

func ruleWarnings(v check.RuleVerdict, subject string) []checkWarning {
	switch v {
	case check.RuleIgnoresCode:
		return []checkWarning{{"rule_ignores_code", "This rule never mentions " + subject + ", so this pass says nothing about the code."}}
	case check.RuleAlwaysTrue:
		return []checkWarning{{"rule_always_true", "This rule is always true, whatever " + subject + " does, so this pass says nothing about the code."}}
	}
	return nil
}

func briefDiagnostic(d check.Diagnostic) proofDiagnostic {
	b := proofDiagnostic{File: d.File, Line: d.Line, Column: d.Column, Generated: true}
	if s := d.Source; s != nil {
		b.File, b.Line, b.Column, b.Generated = s.File, s.Line, s.Column, false
	}
	message := d.Message
	if len(d.Goals) > 0 {
		// Lean prints the goals inside the message. Keep them in one place.
		var kept []string
		for line := range strings.SplitSeq(message, "\n") {
			if strings.HasPrefix(line, "case ") || strings.HasPrefix(line, "⊢") ||
				len(d.Goals[0].Hypotheses) > 0 && strings.HasPrefix(d.Goals[0].Hypotheses[0], line) {
				break
			}
			kept = append(kept, line)
		}
		message = strings.TrimSpace(strings.Join(kept, "\n"))
	}
	b.Message = shorten(message)
	for _, g := range d.Goals[:min(len(d.Goals), maxGoals)] {
		brief := check.LeanGoal{Case: g.Case, Goal: shorten(g.Goal), Hypotheses: []string{}}
		for _, h := range g.Hypotheses {
			brief.Hypotheses = append(brief.Hypotheses, shorten(h))
		}
		b.Goals = append(b.Goals, brief)
	}
	return b
}

func shorten(s string) string {
	if len(s) <= maxText {
		return s
	}
	return strings.ToValidUTF8(s[:maxText], "") + " … (shortened; the receipt has the full text)"
}

// brief drops the evidence that only the receipt needs to carry.
func (r verificationReport) brief() verificationReport {
	r.Checks = slices.Clone(r.Checks)
	for i := range r.Checks {
		c := &r.Checks[i]
		c.Report, c.Inputs = nil, nil
		if len(c.Diagnostics) > 0 {
			// The diagnostics repeat the Lean output that follows this line.
			c.Error, _, _ = strings.Cut(c.Error, "\n")
		}
		if isLeanEngine(c.Engine) {
			// Failed tests end with their timeline and replay command.
			c.Error = shorten(c.Error)
		}
	}
	return r
}

// checkText is the outcome of one check without its platform.
func (c verificationCheck) checkText() (headline string, details []string) {
	if c.passes() {
		headline, details = c.passText()
	} else {
		headline, details = c.failText()
	}
	if c.AgeSeconds != nil && c.Freshness == "fresh" {
		headline += fmt.Sprintf(" (recorded %s ago)", age(*c.AgeSeconds))
	}
	return headline, details
}

func age(seconds int64) string {
	d := time.Duration(seconds) * time.Second
	switch {
	case d < time.Minute:
		return fmt.Sprintf("%ds", seconds)
	case d < time.Hour:
		return fmt.Sprintf("%dm", int(d.Minutes()))
	case d < 48*time.Hour:
		return fmt.Sprintf("%dh", int(d.Hours()))
	}
	return fmt.Sprintf("%dd", int(d.Hours())/24)
}

func (c verificationCheck) passText() (string, []string) {
	var details []string
	for _, w := range c.Warnings {
		details = append(details, "⚠ "+w.Message)
	}
	if !isLeanEngine(c.Engine) {
		var boundary struct {
			TrustBoundary string `json:"trust_boundary"`
		}
		if json.Unmarshal(c.Report, &boundary) == nil && boundary.TrustBoundary != "" {
			details = append(details, boundary.TrustBoundary)
		}
		var model quintReport
		if c.Engine == engineQuint && json.Unmarshal(c.Report, &model) == nil && model.Simulation != nil {
			details = append(details, fmt.Sprintf("The invariant %s held in %d random runs of up to %d steps.", model.Invariant, model.Simulation.Samples, model.Simulation.MaxSteps))
		}
		if c.Engine == engineConformance {
			// Saved and generated traces support different claims.
			var scope strings.Builder
			writeConformanceScope(&scope, c)
			for line := range strings.Lines(scope.String()) {
				details = append(details, strings.TrimPrefix(strings.TrimRight(line, "\n"), "  "))
			}
		}
		details = append(details, "Details: vergo explain "+c.Target)
		switch c.Status {
		case "simulated":
			return "random runs of the model found no violation", details
		case "checked_bounded":
			return "the model has no violation within its step limit", details
		}
		if c.testsModel() {
			return "the code matched the model in every run", details
		}
		return "the Go tests passed", details
	}
	switch {
	case c.Contract != "":
		details = append(details, "Rule: "+c.Contract)
	case c.Spec != "":
		details = append(details, "Rule: built-in "+c.Spec)
	default:
		details = append(details, "Rule: built-in "+c.Profile)
	}
	for _, note := range c.Assumptions {
		details = append(details, "Note: "+note)
	}
	return c.subject() + " follows its rule for every input the rule covers", details
}

func (c verificationCheck) failText() (string, []string) {
	next := "Next: " + c.Rerun
	if len(c.Diagnostics) > 0 {
		var details []string
		headline := "the proof does not go through yet"
		switch {
		case c.ErrorCode == "contract_error":
			headline = "the rule does not compile"
			next = "Next: fix " + c.Contract + ", then run " + c.Rerun
		case c.ErrorCode == "translation_error":
			headline = "the generated Lean model does not compile, which is a Vergo problem"
		default:
			next = "Next: edit " + c.Proof + ", then run " + c.Rerun
			if strings.Contains(c.Diagnostics[0].Message, "Incomplete proof") {
				return "the proof is not written yet", []string{next}
			}
			details = append(details, "This does not show that "+c.subject()+" is wrong. The proof may need more steps, or the rule may be false for some input.")
		}
		return headline, append(append(details, c.Diagnostics[0].lines()...), next)
	}
	headline := "the check could not finish"
	if f := c.failure(); f != nil {
		return f.Headline(), append(c.errorLines(), "Next: "+f.Next()+", then run "+c.Rerun)
	}
	switch c.ErrorCode {
	case "missing_receipt":
		return "not checked yet", []string{next}
	case "stale_receipt":
		return "changed since the last check", []string{next}
	case "inputs_changed":
		headline = "files changed during the check"
	case "unsupported":
		headline = "Vergo cannot translate this function yet"
		next = "Next: vergo scan " + c.Selector
	case "refuted":
		headline = "the model breaks its own invariant"
		next = "Next: fix the model, then run " + c.Rerun
	case "proof_error":
		headline = "the proof was not accepted"
	case "timeout":
		headline = "the check ran out of time"
	case "linked_target_unverified":
		headline = "a target this one depends on has no current pass"
		var open []string
		for id, state := range c.LinkStatuses {
			if state != "fresh" {
				open = append(open, id)
			}
		}
		slices.Sort(open)
		// This check itself counts again as soon as the others pass.
		next = "Next: vergo verify " + strings.Join(open, " ")
	default:
		if c.Completed && c.Status != "" {
			headline = "failed (" + c.Status + ")"
			switch {
			case c.Status == "vacuous_spec" && c.Error == quint.NoSteps:
				headline = "the model never takes a step"
				next = "Next: fix the model, then run " + c.Rerun
			case strings.Contains(c.Error, raceMark):
				headline = "the code or the test has a data race"
			}
		}
	}
	return headline, append(c.errorLines(), next)
}

// failure is the recorded reason why the tests of a check failed, if they
// all failed for one.
func (c verificationCheck) failure() *conformance.Failure {
	var r conformanceReport
	if c.Engine != engineConformance || c.ErrorCode != "conformance_failed" || json.Unmarshal(c.Report, &r) != nil {
		return nil
	}
	for _, a := range r.Artifacts {
		if a.Failure != nil {
			return a.Failure
		}
	}
	return nil
}

func (c verificationCheck) testsModel() bool {
	var r conformanceReport
	return json.Unmarshal(c.Report, &r) == nil && slices.ContainsFunc(r.Artifacts, func(a conformance.Artifact) bool { return a.Method == "mbt" })
}

func (c verificationCheck) errorLines() []string {
	if c.Error == "" {
		return nil
	}
	lines := strings.Split(strings.Trim(c.Error, "\n"), "\n")
	if isLeanEngine(c.Engine) && len(lines) > maxErrorLines {
		lines = append(lines[:maxErrorLines], "… (full output in "+c.Receipt+")")
	}
	return lines
}

func (d proofDiagnostic) lines() []string {
	message := strings.Split(d.Message, "\n")
	at := fmt.Sprintf("%s:%d:%d", d.File, d.Line, d.Column+1)
	if d.Generated {
		at = "generated " + at
	}
	out := []string{at + ": " + message[0]}
	for _, line := range message[1:min(len(message), maxErrorLines)] {
		out = append(out, "  "+line)
	}
	if len(d.Goals) == 0 {
		return out
	}
	g := d.Goals[0]
	out = append(out, "Lean still needs a proof of:")
	for _, h := range g.Hypotheses {
		out = append(out, "  "+strings.ReplaceAll(h, "\n", "\n  "))
	}
	return append(out, "  ⊢ "+strings.ReplaceAll(g.Goal, "\n", "\n  "))
}

// verificationText is the default output of verify and status.
func verificationText(r verificationReport, statusOnly bool) string {
	type block struct {
		target, text, details string
		passed                bool
		platforms             []string
	}
	var blocks []block
	platforms := make(map[string]int)
	warned := make(map[string]bool)
	proved := false
	refuted := make(map[string]bool)
	for _, c := range r.Checks {
		refuted[c.Target] = refuted[c.Target] || c.Status == "refuted" || c.ErrorCode == "refuted"
	}
	for _, c := range r.Checks {
		if f := c.failure(); f != nil && f.Kind == conformance.FailModel {
			// The check of the model shows how it breaks.
			for _, model := range c.Implements {
				if refuted[model] {
					c.Error = "See " + model + "."
				}
			}
		}
		headline, details := c.checkText()
		b := block{target: c.Target, text: headline, details: strings.Join(details, "\n"), passed: c.passes(), platforms: []string{c.Platform}}
		proved = proved || b.passed && isLeanEngine(c.Engine)
		platforms[c.Target]++
		if len(c.Warnings) > 0 {
			warned[c.Target] = true
		}
		// Platforms that agree share one entry.
		i := slices.IndexFunc(blocks, func(o block) bool {
			return o.target == b.target && o.passed == b.passed && o.text == b.text && o.details == b.details
		})
		if i >= 0 {
			blocks[i].platforms = append(blocks[i].platforms, c.Platform)
		} else {
			blocks = append(blocks, b)
		}
	}
	var out strings.Builder
	failed := make(map[string]bool)
	for _, b := range blocks {
		mark := "✓"
		if !b.passed {
			mark = "✗"
			failed[b.target] = true
		}
		fmt.Fprintf(&out, "%s %s: %s", mark, b.target, b.text)
		if len(b.platforms) != platforms[b.target] {
			fmt.Fprintf(&out, " [%s]", strings.Join(b.platforms, ", "))
		}
		out.WriteByte('\n')
		if b.details != "" {
			fmt.Fprintf(&out, "  %s\n", strings.ReplaceAll(b.details, "\n", "\n  "))
		}
	}
	fmt.Fprintf(&out, "\n%d of %s passed", len(platforms)-len(failed), plural(len(platforms), "target"))
	if len(warned) > 0 {
		fmt.Fprintf(&out, ", %d with a warning", len(warned))
	}
	out.WriteByte('.')
	if statusOnly {
		out.WriteString(" These are recorded results. Nothing was checked again.")
	}
	if proved {
		out.WriteString("\nA proof covers Vergo's model of each function. It does not cover callers, concurrency, or whether the rule itself is right.")
	}
	return out.String()
}

func plural(n int, noun string) string {
	if n == 1 {
		return "1 " + noun
	}
	return fmt.Sprintf("%d %ss", n, noun)
}
