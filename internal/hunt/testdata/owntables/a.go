// Package owntables returns and keeps slices of its own package variables. Each
// group has a type of element of its own, because a write to one slice of
// numbers counts for all variables that it could be.
package owntables

// Nothing writes bytes that could be these.

var own, part = []byte{1, 2}, []byte{4, 5, 6}

func ownEnd(b bool) []byte {
	if b {
		return own
	}
	return nil
}

func Own(b bool) (int, bool, string) {
	x := ownEnd(b)
	return len(x), x == nil, string(x)
}

func Part(n int) string {
	x := part[:1]
	return string(x) + string(x[:n])
}

func PartOf(n int) (string, int) {
	x := part[1:2]
	y := x[n:]
	return string(y), len(y)
}

type frame struct {
	head, tail []byte
	size       int
}

func (f *frame) set(b bool) {
	if f.head = own; b {
		f.tail = f.head
	}
	f.size = len(f.head) + len(f.tail)
}

func Method(b bool, n byte) (string, string, int, bool) {
	f := frame{tail: []byte{n}}
	f.set(b)
	return string(f.head), string(f.tail), f.size, f.tail == nil
}

func Copies(n byte) (string, string, string) {
	x := append([]byte{n}, own...)
	x[1] = n
	y := []byte(string(own))
	y[0]++
	return string(x), string(y), string(own)
}

// Some code writes the elements.

var hit, taken = []int8{4, 5}, []int8{6, 7}

func hits() []int8 { return hit }

func total(xs []int8) (n int8) {
	for i, x := range xs {
		n += x * int8(i+2)
	}
	return n
}

type box struct{ b []int8 }

func (b *box) set(n int8) { b.b[0] = n }

func Hit(n int8) (int8, int8) {
	b := box{hits()}
	b.set(n)
	return total(b.b), total(hits())
}

func take() []int8 { return taken }

func Pointer(n int8) (int8, int8) {
	x := take()
	p := &x[1]
	*p = n
	return total(x), total(take())
}

var cut = []uint16{4, 5}

func cuts() []uint16 { return cut[:1] }

func sum(xs []uint16) (n uint16) {
	for i, x := range xs {
		n += x * uint16(i+2)
	}
	return n
}

func Cut(n uint16) (uint16, uint16) {
	x := append(cuts(), n)
	return sum(x), sum(cut)
}

var literal = []int32{6, 7}

func Literal(n int32) (int32, int32) {
	x := literal
	set := func() { x[0] = n }
	set()
	return x[0], literal[0]
}

var many = [2][]uint32{{1}, {2}}

func Many(i int, n uint32) (uint32, uint32) {
	x := many[i]
	x[0] = n
	return x[0], many[0][0]
}

var kept = []uint8{9}

type both struct{ a, b []uint8 }

func swap(x both) both { return both{x.b, x.a} }

func Swapped(n uint8) (string, string) {
	x := swap(both{kept, []uint8{n}})
	return string(x.a), string(x.b)
}
