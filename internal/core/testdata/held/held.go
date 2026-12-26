// Package held has methods that change elements of a slice that a struct holds.
package held

type Item struct {
	N, M int
	Tag  string
}

type Words struct{ bits []uint64 }

type Board struct {
	Cells []int
	Other []int
	Items []Item
	Moves int
	Deep  Words
}

type Counts []int

func newBoard(n int) *Board {
	b := &Board{Cells: make([]int, n), Other: []int{4}, Items: []Item{{1, 2, "a"}, {3, 4, "b"}}, Deep: Words{make([]uint64, 3)}}
	for i := range b.Cells {
		b.Cells[i] = i + 1
	}
	return b
}

func (b *Board) add(i, v int) { b.Cells[i] += v; b.Moves++ }

func (b *Board) swap(i, j int) { b.Cells[i], b.Cells[j] = b.Cells[j], b.Cells[i] }

func (b *Board) fill(v int) {
	cells := b.Cells
	for i := range cells {
		cells[i] = v + i
	}
	cells[0] += b.Cells[1]
}

func (b *Board) tag(i int, tag string) {
	p := &b.Items[i]
	p.Tag = tag
	p.N += p.M
	b.Items[0].M++
	p.M = p.N
}

func (b *Board) atMost(i, most int) bool {
	if i < 0 || i >= len(b.Cells) {
		return false
	}
	if b.Cells[i] > most {
		b.Cells[i] = most
		return true
	}
	b.Moves++
	return false
}

func (b *Board) mark(i, bit uint64) { b.Deep.bits[i>>6] |= 1 << (bit & 63) }

func (b *Board) push(v int) {
	b.Cells = append(b.Cells, v)
	b.Cells[len(b.Cells)-1]++
}

func (b *Board) first(v int) {
	b.Cells = b.Cells[:1]
	b.Cells[0] = v
}

func (b *Board) rest(v int) {
	b.Cells[0] = v
	b.Cells = b.Cells[1:]
	b.Cells[0] = v + 1
}

func (b *Board) running() {
	for i, x := range b.Cells {
		if i+1 < len(b.Cells) {
			b.Cells[i+1] += x
		}
	}
}

func (b *Board) reverse() {
	c := b.Cells
	for i := 0; i < len(c)/2; i++ {
		c[i], c[len(c)-1-i] = c[len(c)-1-i], c[i]
	}
}

func (b *Board) until(v int) int {
	for i, x := range b.Cells {
		b.Cells[i] = 0
		if x == v {
			return i
		}
	}
	return -1
}

func (c *Counts) inc(i int) { (*c)[i]++ }

func Added(i, v int) ([]int, int) {
	b := newBoard(3)
	b.add(i, v)
	b.add(i, 1)
	return b.Cells, b.Moves
}

func Swapped(i, j int) []int { b := newBoard(3); b.swap(i, j); return b.Cells }

func Filled(n, v int) []int { b := &Board{Cells: make([]int, n&3)}; b.fill(v); return b.Cells }

func Tagged(i int, tag string) (Item, Item) {
	b := newBoard(1)
	b.tag(i, tag)
	return b.Items[0], b.Items[1]
}

func AtMost(i, most int) ([]int, bool, int) {
	b := newBoard(3)
	ok := b.atMost(i, most)
	return b.Cells, ok, b.Moves
}

func Marked(i, bit uint64) (uint64, uint64) {
	b := newBoard(1)
	b.mark(i, bit)
	b.mark(5, 0)
	return b.Deep.bits[0], b.Deep.bits[2]
}

func Pushed(v int) []int { b := newBoard(2); b.push(v); return b.Cells }

func First(n, v int) []int { b := newBoard(n & 3); b.first(v); return b.Cells }

func Rest(n, v int) []int { b := newBoard(n & 3); b.rest(v); return b.Cells }

func Running(n int) []int { b := &Board{Cells: []int{n, 1, 2}}; b.running(); return b.Cells }

func Reversed(n int) []int { b := &Board{Cells: []int{n, 1, 2, 3}}; b.reverse(); return b.Cells }

func Until(n, v int) ([]int, int) { b := newBoard(n & 3); at := b.until(v); return b.Cells, at }

// Apart shows that a copy of the struct shares only the slices that nobody writes.
func Apart(v int) (int, int) {
	b := newBoard(2)
	c := *b
	b.add(0, v)
	return c.Other[0], b.Cells[0]
}

func Either(v int) (int, int) {
	b := newBoard(2)
	if v > 0 {
		b.Cells[0] = v
	} else {
		b.Other[0] = v
	}
	return b.Cells[0], b.Other[0]
}

func Tally(xs []int) Counts {
	c := make(Counts, 4)
	for _, x := range xs {
		if x >= 0 {
			c.inc(x & 3)
		}
	}
	return c
}

// Copied changes a copy, so the argument keeps its elements.
func Copied(xs []int, i, v int) ([]int, int) {
	ys := append([]int(nil), xs...)
	if i < 0 || i >= len(xs) {
		return ys, 0
	}
	ys[i] = v
	return ys, xs[i]
}

func Shifted(xs []int, by int) []int {
	ys := append([]int(nil), xs...)
	for i := range ys {
		ys[i] += by
	}
	return append(ys, xs...)
}

func call(f func(int), v int) { f(v) }

func (b *Board) renew(v int) { b.Cells = []int{v, v}; b.Cells[1]++ }

func (b *Board) put(v int) { b.Cells[0] = v }

// passed reads the first cells after methods that got them as a function value
// changed or replaced them.
func (b *Board) passed(v int) (int, int) {
	cells := b.Cells
	call(b.renew, v)
	return cells[0], b.Cells[1]
}

func (b *Board) stored(v int) int {
	cells := b.Cells
	call(b.put, v)
	return cells[0]
}

func Passed(v int) (int, int, int) {
	b := newBoard(2)
	x := b.stored(v)
	y, z := b.passed(v + 7)
	return x, y, z
}

func (b Board) head() int { return b.Cells[0] }

// Bound calls a function that got the cells before the write.
func Bound(v int) int {
	b := Board{Cells: make([]int, 2)}
	head := b.head
	b.Cells[0] = v
	return head()
}
