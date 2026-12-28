package found

// A slice literal that code extends and then changes. Append makes a new array
// only if it adds something. Without that, both names have one array, and the
// model missed that the change shows in the result.
type tray struct{ cups []int }

func (t *tray) set(n int) { t.cups[0] = n }

func joined(a, b []int) []int { return append(a, b...) }

func GrownThenSet(n int, xs []int) []int {
	t := tray{cups: []int{1}}
	out := append(t.cups, xs...)
	t.cups[0] = n
	return out
}

func JoinedThenSet(n int, xs []int) []int {
	t := tray{cups: []int{1}}
	out := joined(t.cups, xs)
	t.cups[0] = n
	return out
}

func GrownInLoop(n int, xs []int) int {
	t, sum := tray{}, 0
	for i := range 3 {
		t.cups = []int{i}
		out := append(t.cups, xs...)
		t.cups[0] = n
		sum = sum*3 + out[0]
	}
	return sum
}

func SetResult(n int, xs []int) (int, int) {
	t := tray{cups: []int{1}}
	u := tray{cups: append(t.cups, xs...)}
	u.set(n)
	return t.cups[0], u.cups[0]
}

// One more element always makes a new array.
func GrownByOne(n int) (int, int) {
	t := tray{cups: []int{1}}
	out := append(t.cups, 2)
	t.cups[0] = n
	return out[0], t.cups[0]
}
