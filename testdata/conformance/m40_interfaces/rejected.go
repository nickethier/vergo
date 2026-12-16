package interfaces

func Open(r Reader) uint64 { return r.Read() }
func NilCall() uint64      { var r Reader = (*Cell)(nil); return r.Read() }
func Must(n uint64) uint64 { var r Reader = Value{n}; return r.(Value).N }

type Writer struct{ N uint64 }

func (p *Writer) Read() uint64 { p.N++; return p.N }
func Write(n uint64) uint64    { var r Reader = &Writer{n}; return r.Read() }

type Empty struct{}

func ZeroSize() bool {
	var x any = &Empty{}
	return x == any(&Empty{})
}

func Deref(n uint64) uint64 {
	var x Reader = &Cell{n}
	p, ok := x.(*Cell)
	if ok {
		return p.N
	}
	return 0
}
