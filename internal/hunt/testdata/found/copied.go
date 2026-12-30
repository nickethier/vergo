package found

// Copies of a struct that a call returns. The copy shares the list with the
// struct, so a store through one of them shows in the other. The model forgot
// the store when the list was changed in a loop.
type copied struct {
	Xs []int
	N  int
}

func copiedPointer(x int) *copied { return &copied{Xs: []int{x, 0}} }
func copiedValue(x int) copied    { return copied{Xs: []int{x, 0}} }

func CopiedPointer(x int) int {
	p := copiedPointer(1)
	q := *p
	for i := range 2 {
		q.Xs[i] = x
	}
	return p.Xs[1]
}

func CopiedValue(x int) int {
	p := copiedValue(1)
	q := p
	for i := range 2 {
		q.Xs[i] = x
	}
	return p.Xs[1]
}

func CopiedBack(x int) int {
	p := copiedPointer(1)
	q := *p
	for i := range 2 {
		p.Xs[i] = x
	}
	return q.Xs[1]
}

func CopiedCounted(x int) int {
	p := copiedPointer(1)
	q := *p
	for range q.Xs {
		q.Xs[1] = x
		q.N++
	}
	return p.Xs[1]*10 + q.N + p.N
}

func CopiedOnly(x int) int {
	q := *copiedPointer(1)
	for i := range 2 {
		q.Xs[i] = x
	}
	return q.Xs[1]*10 + q.N
}
