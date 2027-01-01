// Package modpilot is the opt-in contract experiment. It never writes
// production receipts and never runs user code except in explicit try mode.
package modpilot

import (
	"github.com/nickethier/vergo/internal/condition"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

type Request struct {
	Suggest   bool
	Action    string
	Dir       string
	Scope     mc.Selection
	Summaries bool
	Safety    bool
}

type Result struct {
	State  string
	Detail string
}

type Operation struct {
	Owner                     mc.Target
	Operation, Location, Path string
	Inputs                    []string
	Assumptions               []string
	Claim                     string
}
type Advice struct {
	Target                            mc.Target
	Location, Path, Condition, Detail string
	Domain                            mc.Domain
	Affected                          []mc.Site
}
type Report struct {
	Advice                              []Advice
	Operations                          []Operation
	Safety                              Result
	SummaryCalls, SummaryClaims         int
	Scope                               mc.Selection
	Mode                                string
	State                               string
	Discovery, Implementations, Callers Result
	Declarations                        []Declaration
	Domains                             []condition.DomainReport
	Inventory                           mc.Inventory
	Obligations                         []mc.Root
	Violations                          []mc.Replay
}

type Declaration struct {
	Target            mc.Target
	Location          string
	Requires, Ensures []string
}

// Success means only that the requested operation succeeded. Status and
// sampled executions cannot establish universal properties.
func (r Report) Success() bool {
	return r.State == "inventoried" || r.State == "sampled" || r.State == "verified"
}
