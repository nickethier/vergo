// Package contract is a compile-only stand-in for the MC1 marker API.
package contract

type C struct{}

func (C) For(any)       {}
func (C) Requires(bool) {}
func (C) Ensures(bool)  {}
