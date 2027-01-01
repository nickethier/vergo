// Package incremental reuses untrusted proof artifacts across regenerated
// scalar plans. No result is a production receipt or a source refutation.
package incremental

import (
	"errors"
	"regexp"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/leanengine"
	"github.com/nickethier/vergo/internal/logic"
)

type Selection struct {
	Dir       string
	Run       *regexp.Regexp
	Contracts []condition.Requires
	Patterns  []string
}

type Options struct {
	Policy   engine.Policy
	Budget   time.Duration       // total, including plan generation and validation
	CacheDir string              // empty disables all cache I/O
	Lean     *leanengine.Adapter // current trusted adapter for Lean, both or replay
}

type Decision string

const (
	Checked    Decision = "checked"
	Unresolved Decision = "unresolved"
	Invalid    Decision = "invalid"
)

// Report includes current source occurrences even when claims coincide.
// Only a nil error and Checked together establish the experimental plan.
type Report struct {
	Decision Decision
	Policy   engine.Policy
	Manifest []condition.Source
	Roots    []logic.Located
	Claims   []Claim
}

type Claim struct {
	ID       logic.ID
	Origins  []logic.Origin
	Evidence []Evidence
}

// Evidence describes a single candidate path. Replay binds both results.
// Reused means a stored candidate avoided search. Every check is fresh.
type Evidence struct {
	RequestID   string
	Kind        engine.Kind
	Reused      bool
	Status      engine.Status
	Reason      string
	Witness     *engine.Assignment
	NativeBuild string
	Native      *certificate.Result
	Lean        *leanengine.Check
	Replay      *leanengine.ReplayCheck
}

var ErrInvalid = errors.New("invalid incremental evidence")
