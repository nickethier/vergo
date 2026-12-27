package reserved

type number interface{ ~uint16 | ~uint32 }

// search is strconv.bsearch.
func search[S ~[]E, E number](s S, v E) (int, bool) {
	i, j := 0, len(s)
	for i < j {
		h := i + (j-i)>>1
		if s[h] < v {
			i = h + 1
		} else {
			j = h
		}
	}
	return i, i < len(s) && s[i] == v
}

func through[E number](s []E, v E) (int, bool) { return search(s, v) }

func fill[E number](s []E, v E) {
	for i := range s {
		s[i] = v
	}
}

func fillLater[E number](s []E, v E) { fill(s, v) }

func same[S ~[]E, E number](s S) S { return s }

func call[E number](s []E, f func([]E)) { f(s) }

func address[E number](s []E) *E { return &s[1] }

var (
	small    = []uint16{2, 3, 5, 0x100}
	large    = []uint32{2, 70000, 80000}
	filled   = []uint16{1, 2}
	later    = []uint16{1, 2}
	returned = []uint16{1, 2}
	called   = []uint16{1, 2}
	pointed  = []uint16{1, 2}
)

func Small(v uint16) (int, bool) {
	table := small
	return search(table, v)
}

func Large(v uint32) (int, bool) { return through(large, v) }

func Fill()           { fill(filled, 7) }
func FillLater()      { fillLater(later, 7) }
func Return()         { same(returned)[0] = 7 }
func Call()           { call(called, func(s []uint16) { s[0] = 7 }) }
func Address()        { *address(pointed) = 7 }
func Filled() uint16  { return filled[0] }
func Later() uint16   { return later[0] }
func Back() uint16    { return returned[0] }
func Called() uint16  { return called[0] }
func Pointed() uint16 { return pointed[0] }
