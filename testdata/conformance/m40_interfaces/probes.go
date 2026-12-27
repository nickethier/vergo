package interfaces

type Reader interface{ Read() uint64 }
type Value struct{ N uint64 }
type Cell struct{ N uint64 }

func (v Value) Read() uint64 { return v.N }
func (p *Cell) Read() uint64 { return p.N + 1 }

func Dispatch(n uint64, pointer bool) uint64 {
	var r Reader = Value{n}
	if pointer {
		p := &Cell{}
		r = p
		p.N = n
	}
	return r.Read()
}

func Switch(n uint64, boxed, pointer bool) uint64 {
	var r Reader
	if boxed {
		r = Value{n}
		if pointer {
			r = (*Cell)(nil)
		}
	}
	switch v := r.(type) {
	case nil:
		return 1
	case Value:
		return v.N
	case *Cell:
		if v == nil {
			return 2
		}
	}
	return 3
}

func Assert(n uint64, pointer bool) uint64 {
	var r Reader = Value{n}
	if pointer {
		r = (*Cell)(nil)
	}
	v, ok := r.(Value)
	if ok {
		return v.N
	}
	return v.N + 1
}

func Equal(a, b uint64, pointer bool) bool {
	var r Reader = Value{a}
	if pointer {
		r = &Cell{a}
	}
	return r == Reader(Value{b})
}

func Alias(n uint64, same bool) bool {
	p := &Cell{n}
	var r Reader = p
	if !same {
		r = &Cell{n}
	}
	return r == Reader(p)
}

type Writer struct{ N uint64 }

func (p *Writer) Read() uint64 { p.N++; return p.N }
func Write(n uint64) uint64    { var r Reader = &Writer{n}; return r.Read() }
