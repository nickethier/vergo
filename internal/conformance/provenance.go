package conformance

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
	"strings"

	"github.com/nickethier/vergo/internal/itf"
)

// EnvTarget identifies the manifest entry selected by verify. Plain go test
// has no manifest target and checks the test and model identity directly.
const EnvTarget = "VERGO_CONFORMANCE_TARGET"

// Provenance is the optional #meta.vergo header. It binds a saved execution to
// a replay configuration. It cannot establish reachability in the current model.
type Provenance struct {
	Test            string   `json:"test"`
	Target          string   `json:"target,omitempty"`
	Observe         []string `json:"observe,omitempty"`
	Seed            string   `json:"seed,omitempty"`
	SpecSHA256      string   `json:"spec_sha256,omitempty"`
	Module          string   `json:"module,omitempty"`
	Invariant       string   `json:"invariant,omitempty"`
	SourceSHA256    string   `json:"source_sha256,omitempty"` // reviewed input before promotion
	ExecutionSHA256 string   `json:"execution_sha256,omitempty"`
}

// Identity returns the trace binding expected by this driver.
func (r ReplayResult) Identity() Provenance {
	return Provenance{Test: r.Test, Target: r.Target, Observe: r.Observe, SpecSHA256: r.SpecSHA256, Module: r.Module, Invariant: r.Invariant}
}

// CheckBinding returns nil, nil for unannotated historical ITF. Legacy
// annotations predate execution digests and manifest target selection.
func CheckBinding(tr *itf.Trace, r ReplayResult) (*Provenance, error) {
	value, present := tr.Meta["vergo"]
	if !present {
		return nil, nil
	}
	fields, ok := value.(map[string]any)
	if !ok {
		return nil, errors.New("invalid ITF #meta.vergo: expected object")
	}
	// Struct decoding alone accepts case aliases and null scalar fields.
	for k, v := range fields {
		switch k {
		case "test", "target", "module", "invariant", "seed", "spec_sha256", "source_sha256", "execution_sha256":
			if s, ok := v.(string); !ok || s == "" {
				return nil, fmt.Errorf("invalid ITF #meta.vergo.%s: expected non-empty string", k)
			}
		case "observe":
			values, ok := v.([]any)
			if !ok || slices.Contains(values, nil) {
				return nil, errors.New("invalid ITF #meta.vergo.observe: expected string array")
			}
		default:
			return nil, fmt.Errorf("unknown ITF #meta.vergo field %q", k)
		}
	}
	data, err := json.Marshal(fields)
	if err != nil {
		return nil, err
	}
	var p Provenance
	if err := json.Unmarshal(data, &p); err != nil {
		return nil, fmt.Errorf("invalid ITF #meta.vergo: %w", err)
	}
	var changed []string
	for _, c := range []struct {
		what string
		same bool
	}{
		{"the test", p.Test != "" && p.Test == r.Test},
		{"the target", p.Target == "" || r.Target == "" || p.Target == r.Target},
		{"the model", p.SpecSHA256 == r.SpecSHA256},
		{"the module of the model", p.Module == r.Module},
		{"the invariant", p.Invariant == r.Invariant},
		{"the list in Observe", slices.Equal(p.Observe, r.Observe)},
	} {
		if !c.same {
			changed = append(changed, c.what)
		}
	}
	if len(changed) > 0 {
		return nil, &StaleTrace{changed}
	}
	if p.SourceSHA256 != "" {
		if b, err := hex.DecodeString(p.SourceSHA256); err != nil || len(b) != sha256.Size || p.Target == "" || p.ExecutionSHA256 == "" {
			return nil, errors.New("invalid promoted ITF provenance")
		}
	}
	if p.ExecutionSHA256 != "" && p.ExecutionSHA256 != tr.ExecutionSHA256() {
		return nil, errors.New("saved MBT execution differs from its recorded digest")
	}
	return &p, nil
}

// StaleTrace says why saved steps no longer belong to a test.
type StaleTrace struct{ Changed []string }

func (e *StaleTrace) Error() string {
	return "these steps were saved for another version of " + strings.Join(e.Changed, " and ")
}

// BindTrace annotates a reviewed case with its exact source digest. Reject
// conflicting annotations rather than repairing them on promotion.
func BindTrace(data []byte, r ReplayResult) ([]byte, error) {
	if strings.TrimSpace(r.Target) == "" || r.Test == "" {
		return nil, errors.New("promotion requires a manifest target and test")
	}
	tr, err := itf.Parse(data)
	if err != nil {
		return nil, err
	}
	old, err := CheckBinding(tr, r)
	if err != nil {
		return nil, err
	}
	p := r.Identity()
	if old != nil {
		p.Seed = old.Seed
	}
	p.SourceSHA256 = fmt.Sprintf("%x", sha256.Sum256(data))
	return AnnotateTrace(data, p, 0)
}

// AnnotateTrace records a failure or a prefix of a previously checked trace.
// Keep raw ITF values intact, including arbitrary precision integers.
func AnnotateTrace(data []byte, p Provenance, states int) ([]byte, error) {
	tr, err := itf.Parse(data)
	if err != nil {
		return nil, err
	}
	var doc map[string]json.RawMessage
	if err := json.Unmarshal(data, &doc); err != nil {
		return nil, err
	}
	meta := make(map[string]json.RawMessage)
	if raw := doc["#meta"]; raw != nil {
		if err := json.Unmarshal(raw, &meta); err != nil || meta == nil {
			return nil, errors.New("invalid ITF metadata")
		}
	}
	if states > 0 {
		var history []json.RawMessage
		if err := json.Unmarshal(doc["states"], &history); err != nil || len(history) < states {
			return nil, errors.New("invalid ITF prefix")
		}
		tr.States = tr.States[:states]
		doc["states"], _ = json.Marshal(history[:states])
	}
	p.ExecutionSHA256 = tr.ExecutionSHA256()
	meta["vergo"], _ = json.Marshal(p)
	doc["#meta"], _ = json.Marshal(meta)
	return json.MarshalIndent(doc, "", "  ")
}
