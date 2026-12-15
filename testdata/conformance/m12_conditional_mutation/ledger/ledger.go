// Package ledger checks reuse with a different field order and nested control flow.
package ledger

type Ledger struct {
	Tag     uint16
	Balance uint64
}

func (l *Ledger) Apply(enabled, bonus bool) uint64 {
	old := l.Balance
	if enabled {
		l.Balance++
		if bonus {
			l.Balance++
		}
	} else {
		return old
	}
	return l.Balance
}
