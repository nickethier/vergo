package leanengine

// Environment identifies the trusted Lean installation prepared by New.
// An identity match never authorizes reuse without a fresh check.
func (a *Adapter) Environment() [32]byte { return a.env }
