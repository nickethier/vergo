// Package induction checks the supported read-only range patterns in the
// semantic IR. Every continuing edge consumes an element. Fail closed on
// unrepresented exits, aliases, mutations, invariant or variant changes.
package induction

type Phase string

const (
	Initiation   Phase = "initiation"
	Preservation Phase = "preservation"
	Exit         Phase = "exit"
	EarlyReturn  Phase = "early-return"
	Decrease     Phase = "decrease"
	Frame        Phase = "frame"
	Bounds       Phase = "bounds"
)
