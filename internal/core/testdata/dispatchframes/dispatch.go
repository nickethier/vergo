package dispatchframes

type Reader interface{ Read() uint64 }
type Cell struct{ N uint64 }
type Snapshot struct{ N uint64 }

func (p *Cell) Read() uint64    { return p.N + 1 }
func (v Snapshot) Read() uint64 { return v.N }

func choose(a, b Reader, first bool) Reader {
	if first {
		return a
	}
	return b
}

func read(r Reader) uint64 { return r.Read() }

func Across(n uint64, live bool) uint64 {
	p, v := &Cell{n}, Snapshot{n}
	r := choose(p, v, live)
	before := read(r)
	p.N += 7
	v.N += 11
	return before*3 + read(r)
}

// Equal contents must not make two distinct allocations compare equal.
func Identity(n uint64, same bool) bool {
	p, q := &Cell{n}, &Cell{n}
	r := choose(p, q, same)
	x, ok := r.(*Cell)
	return ok && Reader(x) == Reader(p)
}

func classify(r Reader) uint64 {
	p, ok := r.(*Cell)
	if r == nil {
		return 1
	}
	if !ok {
		return 2
	}
	if p == nil {
		return 3
	}
	return 4
}

func Kinds(n uint64, boxed bool) uint64 {
	a := choose((*Cell)(nil), nil, boxed)
	b := choose(&Cell{n}, Snapshot{n}, boxed)
	return 10*classify(a) + classify(b)
}

type Writer struct{ N uint64 }

func (p *Writer) Read() uint64 { p.N++; return p.N }
func Mutating() uint64         { return read(&Writer{}) }
func TypedNil() uint64         { return read((*Cell)(nil)) }
func Open(r Reader) uint64     { return read(r) }

var global Reader

func leak(r Reader) Reader { global = r; return r }
func Escape() uint64       { return read(leak(&Cell{})) }

func Indirect(b bool) uint64 {
	f := read
	if b {
		f = classify
	}
	return f(&Cell{})
}
