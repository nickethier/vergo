package records

type Pair struct{ Count, Backup uint64 }
type Counters struct {
	Pair
	Label uint16
}
type Meter struct {
	Counters
	ID uint32
}

func (m *Meter) Read() uint64 { return m.Count }

func (m *Meter) Tick(enabled bool) uint64 {
	old := m.Counters
	if enabled {
		m.Count++
		m.Counters.Pair.Backup = old.Count
	}
	return old.Backup
}

func (m *Meter) Escape() *uint64 { return &m.Count }

type Indirect struct{ *Pair }

func (i *Indirect) Read() uint64 { return i.Count }
