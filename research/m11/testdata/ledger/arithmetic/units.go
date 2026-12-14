// Package arithmetic owns the integer type used by the separate ledger fixture.
package arithmetic

type Units uint64

func Add(x, y Units) Units { return x + y }
