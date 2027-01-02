// Package format defines the internal v1 native proof vocabulary shared
// by checker and producer. See docs/design/logical-verification.md for the grammar.
package format

const (
	Domain     = "vergo.certificate\x00"
	Version    = 1
	MaxSteps   = 1 << 16
	HeaderSize = len(Domain) + 4 + 32 + 4
	MaxBytes   = HeaderSize + 9*MaxSteps
)

const (
	Assume byte = iota + 1
	Refl
	Symm
	Trans
	DoubleNot
	Cancel
	EqTrue
)
