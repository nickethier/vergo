// Package modstate connects modular checks to the reviewed native storage
// and induction models. No model check is a production source verdict.
package modstate

import (
	"github.com/nickethier/vergo/internal/logic"
	mc "github.com/nickethier/vergo/internal/modcontract"
)

const StateVersion = 1

// StateCheck discloses remaining model obligations for independent audit.
type StateCheck struct {
	Version  int
	Target   mc.Target
	Source   [32]byte
	Required []logic.Located
}
