// Package modcontract defines experimental frontend records for modular
// contracts. These records describe verification work, never proof evidence.
package modcontract

import (
	"go/token"
	"go/types"

	"github.com/nickethier/vergo/internal/logic"
)

// Target is relative to one selected build. Receiver and Instance identify
// methods and concrete type arguments, independently of local import names.
type Target struct{ Package, Receiver, Name, Instance string }

// Binding records the resolved declaration. Explicit c.For wins, even when
// the Contract suffix names another function. A nil Explicit means omitted,
// never unresolved. The frontend must reject unresolved expressions first.
type Binding struct {
	Declaration *types.Func
	Explicit    *types.Func
	Context     types.Type
}

type ClauseKind string

const (
	Requires ClauseKind = "requires"
	Ensures  ClauseKind = "ensures"
)

// Clause inputs are the original arguments, followed only for Ensures by
// final results. Predicate is an unconditional, dependency-free scalar claim.
type Clause struct {
	Kind      ClauseKind
	Label     string
	At        token.Position
	Predicate *logic.Obligation
}

type Declaration struct {
	Target  Target
	At      token.Position
	Clauses []Clause
}
type Registry map[Target]Declaration

type Selection struct {
	Patterns, Tags []string
	GOOS, GOARCH   string
	Tests          bool
}

type Site struct {
	Caller, Callee Target
	At             token.Position
	Ordinal        int
	Path           string
}

type RootKind string

const (
	PredicateSafety RootKind = "predicate-safety"
	Implementation  RootKind = "implementation"
	Caller          RootKind = "caller"
	OperationSafety RootKind = "operation-safety"
)

// Root identifies an occurrence separately from the mathematical claim.
// Dependency IDs live on the logic obligation. Only Caller has a call site.
type Root struct {
	Kind   RootKind
	Owner  Target
	Clause string
	Site   *Site
	Claim  logic.ID
}

type Gap struct {
	At     token.Position
	Reason string
}
type Inventory struct {
	Boundaries []Target
	Scope      Selection
	Sites      []Site
	Gaps       []Gap
}

// Replay describes an observed violation, using L1 scalar encodings.
type Replay struct {
	Site              Site
	Clause            string
	Inputs, Arguments []uint64
}
type Domain string

const (
	Witnessed Domain = "witnessed"
	Empty     Domain = "empty"
	Unknown   Domain = "unknown"
)
