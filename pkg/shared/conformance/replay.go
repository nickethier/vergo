package conformance

import (
	"encoding/json"
	"time"
)

// ReplayEnv points at a one-use directory shared by the CLI and a trusted
// mbt.Run test. Diagnostic replays never produce verification artifacts.
const ReplayEnv = "VERGO_MBT_REPLAY"

type ReplayRequest struct {
	Inspect  bool   `json:"inspect,omitempty"`
	Campaign bool   `json:"campaign,omitempty"` // Also resolve the campaign plan during inspection.
	Target   string `json:"target"`
	Test     string `json:"test"`
	Trace    []byte `json:"trace"`
	Budget   int    `json:"budget"` // zero for ordinary replay
	Hunt     *Hunt  `json:"hunt,omitempty"`
}

// Hunt asks for new random runs until one fails or the time is over.
type Hunt struct {
	Time  time.Duration `json:"time"`
	Seed  int64         `json:"seed"`  // Of the first batch. Later ones count up.
	Steps int           `json:"steps"` // At most this many in a run. Zero varies it.
}

// Files that a hunt keeps in the directory of ReplayEnv, for the case that the
// code takes the test process down with it.
const (
	HuntProgressFile = "progress.json"
	HuntCurrentFile  = "current" // The number of the run and the path of its trace.
)

// HuntProgress counts what a hunt has done so far.
type HuntProgress struct {
	Runs     int           `json:"runs"`
	Distinct int           `json:"distinct"`
	Steps    int           `json:"steps"`
	Longest  int           `json:"longest"`
	Untested []string      `json:"untested,omitempty"` // Actions that no run reached.
	Time     time.Duration `json:"time_ns"`
}

// CampaignPlan carries the effective mbt.Plan inputs across the diagnostic
// test boundary. No scenario has been evaluated and no trace has been run.
type CampaignPlan struct {
	Spec           string     `json:"spec"`
	Module         string     `json:"module"`
	Invariant      string     `json:"invariant"`
	RegressionsDir string     `json:"regressions_dir"`
	TracesDir      string     `json:"traces_dir"`
	Traces         int        `json:"traces"`
	MaxSamples     int        `json:"max_samples"`
	MaxSteps       int        `json:"max_steps"`
	Seed           string     `json:"seed"`
	Synctest       bool       `json:"synctest"`
	AllowZeroSteps bool       `json:"allow_zero_steps"`
	Observe        []string   `json:"observe"`
	Gates          []GatePlan `json:"gates"`
}

type GatePlan struct {
	Name      string `json:"name"`
	Scope     string `json:"scope"`
	MinTraces int    `json:"min_traces"`
}

type ReplayResult struct {
	Campaign       *CampaignPlan   `json:"campaign,omitempty"`
	Failure        *Failure        `json:"failure,omitempty"`
	Timeline       []TimelineStep  `json:"timeline,omitempty"`
	ReplayCommand  string          `json:"replay_command,omitempty"`
	RegressionsDir string          `json:"regressions_dir,omitempty"`
	TracesDir      string          `json:"traces_dir,omitempty"`
	SpecSHA256     string          `json:"spec_sha256,omitempty"`
	Module         string          `json:"module,omitempty"`
	Invariant      string          `json:"invariant,omitempty"`
	Observe        []string        `json:"observe,omitempty"`
	Annotated      bool            `json:"annotated,omitempty"`
	Target         string          `json:"target,omitempty"`
	Test           string          `json:"test"`
	Status         string          `json:"status"`
	Steps          int             `json:"steps"`
	Executed       int             `json:"executed"`
	Diagnosis      string          `json:"diagnosis,omitempty"`
	Note           string          `json:"note,omitempty"` // Why a search for a shorter run ended early.
	Attempts       int             `json:"attempts,omitempty"`
	ReducedSteps   int             `json:"reduced_steps,omitempty"`
	Reduced        json.RawMessage `json:"reduced,omitempty"`
	Hunt           *HuntProgress   `json:"hunt,omitempty"`
	Found          json.RawMessage `json:"found,omitempty"` // The run that ended a hunt.
	// How the shorter run fails. The action and the variables are the same as in
	// Failure, and the values can differ.
	ReducedFailure  *Failure       `json:"reduced_failure,omitempty"`
	ReducedTimeline []TimelineStep `json:"reduced_timeline,omitempty"`
	Artifact        string         `json:"artifact,omitempty"`
}
