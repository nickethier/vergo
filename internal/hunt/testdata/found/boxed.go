package found

// A function changes the elements of a list in a struct that it got, through a
// helper. The caller has a second name for the list. The model once kept the old
// elements there.
type boxed struct {
	Xs []int
	N  int
}

type boxedOuter struct{ In boxed }

func boxedSwap(xs []int) {
	if len(xs) > 1 {
		xs[0], xs[1] = xs[1], xs[0]
	}
}

func boxedPointer(b *boxed) *boxed { boxedSwap(b.Xs); return b }

func (b *boxed) changed() *boxed { boxedSwap(b.Xs); return b }

func (o *boxedOuter) deep() *boxedOuter { boxedSwap(o.In.Xs); return o }

func boxedThrough(b *boxed) *boxed { return boxedPointer(b) }

func boxedNothing(b *boxed, n int) int {
	copy(b.Xs, []int{n})
	return b.N
}

func BoxedPointer(x int) int {
	ys := []int{x, 1}
	b := boxedPointer(&boxed{Xs: ys})
	return ys[0]*10 + b.N
}

func BoxedMethod(ys []int) int {
	b := (&boxed{Xs: ys}).changed()
	if len(ys) == 0 {
		return b.N
	}
	return ys[0]
}

func BoxedDeep(x int) int {
	ys := []int{x, 1}
	o := (&boxedOuter{In: boxed{Xs: ys}}).deep()
	return ys[0]*10 + o.In.N
}

func BoxedThrough(x int) int {
	ys := []int{x, 1}
	b := boxedThrough(&boxed{Xs: ys})
	return ys[1]*10 + b.N
}

func BoxedNothing(x int) int {
	ys := []int{1, 2}
	n := boxedNothing(&boxed{Xs: ys}, x)
	return ys[0]*10 + n
}

// BoxedOwn has no second name, so its model is right.
func BoxedOwn(x int) int {
	b := boxedPointer(&boxed{Xs: []int{x, 1}})
	return b.Xs[0]*10 + b.N
}

func boxedNew(x int) *boxed { return &boxed{Xs: []int{x, 1}, N: x} }

func boxedFirst(xs []int, x int) { xs[0] = x }

func boxedAnd(b boxed, xs []int, x int) int {
	xs[0] = x
	return b.Xs[0]
}

// The copy *p shares the list with p.
func BoxedCopy(x, y int) int {
	p := boxedNew(x)
	q := *p
	boxedFirst(p.Xs, y)
	return q.Xs[0]
}

func BoxedArgument(x, y int) int {
	p := boxedNew(x)
	return boxedAnd(*p, p.Xs, y)
}

func BoxedLoop(x, y int) int {
	p := boxedNew(x)
	var q boxed
	for i := range 3 {
		boxedFirst(p.Xs, y+i)
		if i == 0 {
			q = *p
		}
	}
	return q.Xs[0]
}

func BoxedNoCopy(x, y int) int {
	p := boxedNew(x)
	boxedFirst(p.Xs, y)
	return p.Xs[0]*10 + p.N
}
