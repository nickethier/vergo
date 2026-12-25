package storage

type Pgid uint64
type Pgids []Pgid

func (a Pgids) Merge(b Pgids) Pgids {
	out := make(Pgids, 0, len(a)+len(b))
	for {
		if len(a) == 0 {
			return append(out, b...)
		}
		if len(b) == 0 {
			return append(out, a...)
		}
		if a[0] < b[0] {
			out = append(out, a[:1]...)
			a = a[1:]
			continue
		}
		out = append(out, b[:1]...)
		b = b[1:]
	}
}

func Shift(x []uint64) []uint64 {
	y := make([]uint64, len(x)+1)
	copy(y, x)
	copy(y[1:], y)
	return y
}

func Grow(x []uint64) []uint64 {
	y := make([]uint64, len(x))
	copy(y, x)
	return append(y, x...)
}

func Spare(x []uint64) []uint64 {
	return x[len(x):cap(x)]
}

func Escape(x []uint64) []uint64 { return append(x[:0], x...) }
func Write(x []uint64) []uint64  { copy(x, x[1:]); return x }
