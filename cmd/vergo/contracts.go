package main

import (
	"context"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"regexp"
	"slices"
	"strings"

	mc "github.com/nickethier/vergo/internal/modcontract"
	"github.com/nickethier/vergo/internal/modpilot"
)

const contractHelp = `vergo <status|try|verify> --contracts [--tags a,b] [--tests] [--safety] [--suggest] [--platform GOOS/GOARCH] [--json] PACKAGE...
Select Go packages relative to the working directory. --tests includes test callers.
--safety selects only operation checks in status or verify.
--suggest implies --safety for status and shows conditions for review only.
status lists the selected contracts and call sites. try executes trusted Go code
on sampled inputs. verify checks obligations and accepts --summaries to use local
contract summaries. This experiment does not write production receipts.`

var contractTag = regexp.MustCompile(`^[\pL\p{Nd}_.]+$`)
var contractPlatform = regexp.MustCompile(`^[a-z0-9]+/[a-z0-9]+$`)

func contractRequest(action string, args []string) (modpilot.Request, error) {
	req := modpilot.Request{Action: action}
	f := flag.NewFlagSet(action, flag.ContinueOnError)
	f.BoolVar(&req.Scope.Tests, "tests", false, "include test callers")
	if action != "try" {
		f.BoolVar(&req.Safety, "safety", false, "only check supported operation safety")
	}
	if action == "status" {
		f.BoolVar(&req.Suggest, "suggest", false, "show advisory operation conditions")
	}
	if action == "verify" {
		f.BoolVar(&req.Summaries, "summaries", false, "use local contract summaries")
	}
	f.Func("tags", "comma-separated build tags", func(value string) error {
		for _, tag := range strings.Split(value, ",") {
			if !contractTag.MatchString(tag) {
				return fmt.Errorf("invalid Go build tag %q", tag)
			}
			req.Scope.Tags = append(req.Scope.Tags, tag)
		}
		return nil
	})
	f.Func("platform", "target GOOS/GOARCH", func(value string) error {
		if !contractPlatform.MatchString(value) {
			return errors.New("expected GOOS/GOARCH")
		}
		req.Scope.GOOS, req.Scope.GOARCH, _ = strings.Cut(value, "/")
		return nil
	})
	run, patterns, err := parseRuleArgs(f, args)
	if err != nil {
		return req, err
	}
	if run != nil {
		return req, errors.New("-run is unavailable with --contracts")
	}
	if len(patterns) == 0 {
		return req, errors.New("--contracts requires at least one explicit Go package pattern")
	}
	req.Safety = req.Safety || req.Suggest
	req.Scope.Patterns = patterns
	if req.Scope.GOOS == "" {
		platform, err := activePlatform()
		if err != nil {
			return req, err
		}
		req.Scope.GOOS, req.Scope.GOARCH, _ = strings.Cut(platform, "/")
	}
	req.Dir, err = os.Getwd()
	return req, err
}

func runContracts(action string, args []string, w io.Writer) error {
	asJSON := slices.ContainsFunc(args, isJSONFlag)
	args = slices.DeleteFunc(slices.Clone(args), isJSONFlag)
	response := moduleResponse{Version: 1, Command: action, Status: "ok"}
	var human string
	if slices.ContainsFunc(args, asksForHelp) {
		human = contractHelp
		response.Result = map[string]string{"help": human}
	} else if req, err := contractRequest(action, args); err != nil {
		response.Error = &moduleFailure{"invalid_arguments", err.Error()}
	} else {
		report := modpilot.Run(context.Background(), req)
		response.Result = report
		if !asJSON {
			human = contractText(report)
		}
		if !report.Success() {
			response.Error = &moduleFailure{"contracts_" + report.State, "contract " + action + " failed (" + report.State + ")"}
		}
	}
	if response.Error != nil {
		response.Status = "error"
	}
	if asJSON {
		if err := json.NewEncoder(w).Encode(response); err != nil {
			return err
		}
	} else if human != "" {
		if _, err := fmt.Fprintln(w, human); err != nil {
			return err
		}
	}
	if response.Error != nil {
		return response.Error
	}
	return nil
}

func contractName(t mc.Target) string {
	name := t.Package + "." + t.Name
	if t.Receiver != "" {
		name = "(" + t.Receiver + ")." + t.Name
	}
	if t.Instance != "" {
		name += "[" + t.Instance + "]"
	}
	return name
}

func contractSite(s mc.Site) string {
	return fmt.Sprintf("%s → %s at %s (site %d, path %s)", contractName(s.Caller), contractName(s.Callee), s.At, s.Ordinal, s.Path)
}

func contractText(r modpilot.Report) string {
	var b strings.Builder
	fmt.Fprintf(&b, "Experimental contracts  %s  %s\n", r.Mode, r.State)
	s := r.Scope
	fmt.Fprintf(&b, "Build  %s/%s  packages %v  tags %v  test callers %t\n", s.GOOS, s.GOARCH, s.Patterns, s.Tags, s.Tests)
	stage := func(label string, result modpilot.Result) {
		fmt.Fprintf(&b, "%s  %s", label, result.State)
		if result.Detail != "" {
			fmt.Fprintf(&b, "  %s", result.Detail)
		}
		fmt.Fprintln(&b)
	}
	stage("Discovery", r.Discovery)
	stage("Implementations", r.Implementations)
	stage("Callers", r.Callers)
	if r.Mode == "safety" {
		stage("Operations", r.Safety)
		for _, op := range r.Operations {
			fmt.Fprintf(&b, "Operation  %s  %s at %s  %s  inputs %v  assumptions %v  %s\n", contractName(op.Owner), op.Operation, op.Location, op.Path, op.Inputs, op.Assumptions, op.Claim)
		}
	}
	if len(r.Advice) > 0 {
		fmt.Fprintln(&b, "Review only. Conditions describe valid Go inputs and do not change verification.")
		for _, a := range r.Advice {
			if a.Condition == "" {
				fmt.Fprintln(&b, a.Detail)
				continue
			}
			fmt.Fprintf(&b, "Candidate  %s at %s  %s  %s\n  Domain %s. %s\n", contractName(a.Target), a.Location, a.Path, a.Condition, a.Domain, a.Detail)
			for _, site := range a.Affected {
				fmt.Fprintf(&b, "  Affected caller  %s\n", contractSite(site))
			}
		}
	}
	for _, d := range r.Declarations {
		fmt.Fprintf(&b, "Contract  %s at %s\n  entry assumptions %v  guarantees %v\n", contractName(d.Target), d.Location, d.Requires, d.Ensures)
	}
	for _, d := range r.Domains {
		fmt.Fprintf(&b, "Domain  %s  %s", contractName(d.Target), d.Status)
		if d.Status == mc.Witnessed {
			fmt.Fprintf(&b, "  inputs %v", d.Witness)
		}
		fmt.Fprintln(&b)
	}
	for _, t := range r.Inventory.Boundaries {
		fmt.Fprintf(&b, "External boundary  %s\n", contractName(t))
	}
	for _, s := range r.Inventory.Sites {
		fmt.Fprintf(&b, "Call  %s\n", contractSite(s))
	}
	for _, g := range r.Inventory.Gaps {
		fmt.Fprintf(&b, "Coverage gap  %s  %s\n", g.At, g.Reason)
	}
	if r.Mode == "summaries" {
		fmt.Fprintf(&b, "Local summary plan  %d guarantee bridges  %d claims\n", r.SummaryCalls, r.SummaryClaims)
	} else {
		for _, o := range r.Obligations {
			fmt.Fprintf(&b, "Obligation  %s  %s  %s  %x", o.Kind, contractName(o.Owner), o.Clause, o.Claim)
			if o.Site != nil {
				fmt.Fprintf(&b, "  %s", contractSite(*o.Site))
			}
			fmt.Fprintln(&b)
		}
	}
	for _, v := range r.Violations {
		fmt.Fprintf(&b, "Violation  %s  %s  inputs %v  arguments %v\n", contractSite(v.Site), v.Clause, v.Inputs, v.Arguments)
	}
	fmt.Fprint(&b, "Inventory and samples do not establish proofs. No production receipts are written.")
	return b.String()
}
