package memory

type Bucket struct{ Root, Sequence uint64 }
type Meta struct {
	Version uint32
	Root    Bucket
	TxID    uint64
}

func (m *Meta) Copy(dst *Meta) { *dst = *m }

type Cell struct {
	N   uint64
	Tag uint16
}

// Update reads through the second pointer after the first store.
func Update(a, b *Cell, delta uint64) (bool, uint64) {
	if a == nil || b == nil {
		return false, 0
	}
	a.N += delta
	b.N++
	return a == b, a.N
}

func Same(a, b *Cell) bool { return a == b }

func (a *Cell) CopyField(b *Cell) { a.N = b.N }

func Choose(a, b *Cell, first bool) uint64 {
	if first {
		b = a
	}
	return b.N
}
