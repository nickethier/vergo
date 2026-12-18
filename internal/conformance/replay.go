package conformance

import "encoding/json"

// ReplayEnv points at a one-use directory shared by the CLI and a trusted
// mbt.Run test. Diagnostic replays never produce verification artifacts.
const ReplayEnv = "VERGO_MBT_REPLAY"

type ReplayRequest struct {
	Test   string          `json:"test"`
	Trace  json.RawMessage `json:"trace"`
	Budget int             `json:"budget"` // zero for ordinary replay
}

type ReplayResult struct {
	Target       string          `json:"target,omitempty"`
	Test         string          `json:"test"`
	Status       string          `json:"status"`
	Steps        int             `json:"steps"`
	Executed     int             `json:"executed"`
	Diagnosis    string          `json:"diagnosis,omitempty"`
	Attempts     int             `json:"attempts,omitempty"`
	ReducedSteps int             `json:"reduced_steps,omitempty"`
	Reduced      json.RawMessage `json:"reduced,omitempty"`
	Artifact     string          `json:"artifact,omitempty"`
}
