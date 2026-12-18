package conformance

import "encoding/json"

// ReplayEnv points at a one-use directory shared by the CLI and a trusted
// mbt.Run test. Diagnostic replays never produce verification artifacts.
const ReplayEnv = "VERGO_MBT_REPLAY"

type ReplayRequest struct {
	Inspect bool   `json:"inspect,omitempty"`
	Target  string `json:"target"`
	Test    string `json:"test"`
	Trace   []byte `json:"trace"`
	Budget  int    `json:"budget"` // zero for ordinary replay
}

type ReplayResult struct {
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
	Attempts       int             `json:"attempts,omitempty"`
	ReducedSteps   int             `json:"reduced_steps,omitempty"`
	Reduced        json.RawMessage `json:"reduced,omitempty"`
	Artifact       string          `json:"artifact,omitempty"`
}
