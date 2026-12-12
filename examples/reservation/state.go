// Package reservation tracks a fixed pool of capacity in three buckets.
package reservation

type State struct {
	Capacity, Free, Held, Used uint
}

func (s State) Reserve(n uint) (State, bool) {
	if n > s.Free {
		return s, false
	}
	s.Free -= n
	s.Held += n
	return s, true
}

func (s State) Commit(n uint) (State, bool) {
	if n > s.Held {
		return s, false
	}
	s.Held -= n
	s.Used += n
	return s, true
}

func (s State) Release(n uint) (State, bool) {
	if n > s.Used {
		return s, false
	}
	s.Used -= n
	s.Free += n
	return s, true
}

// Cancel returns all outstanding holds.
func (s State) Cancel() State {
	s.Free += s.Held
	s.Held = 0
	return s
}
