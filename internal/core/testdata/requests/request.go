// Package requests exercises interface dispatch inside a helper with a
// by-value request. All implementations intentionally share the interface.
package requests

type Request struct {
	X    uint8
	P, Q *uint8
}

type Service interface{ Value(Request) uint8 }

func use(s Service, r Request) uint8 { return s.Value(r) }

type Echo struct{ Base uint8 }

func (e Echo) Value(r Request) uint8 { return e.Base + r.X }

type Peek struct{ Base uint8 }

func (e Peek) Value(r Request) uint8 {
	if r.P == nil || r.Q == nil {
		return r.X
	}
	return *r.P + *r.Q + e.Base
}

func Forward(x uint8) uint8 { return use(Echo{}, Request{X: x}) }

func Shared(x uint8) uint8 {
	return use(Peek{1}, Request{P: &x, Q: &x})
}

func Select(x uint8, peek bool) uint8 {
	var s Service = Echo{2}
	if peek {
		s = Peek{3}
	}
	return use(s, Request{X: x, P: &x, Q: &x})
}

func Read(r Request) uint8 { return use(Peek{}, r) }

type NilAware struct{ Base uint8 }

func (e *NilAware) Value(r Request) uint8 {
	if e == nil {
		return r.X
	}
	return e.Base
}

func TypedNil(x uint8) uint8 { return use((*NilAware)(nil), Request{X: x}) }

type Strict struct{ Base uint8 }

func (e *Strict) Value(r Request) uint8 { return e.Base + r.X }

func Panic(x uint8) uint8 { return use((*Strict)(nil), Request{X: x}) }

type Writer struct{ Base uint8 }

func (e Writer) Value(r Request) uint8 { *r.P++; return *r.Q }

type Keeper struct{ Base uint8 }

var kept Request

func (e Keeper) Value(r Request) uint8 { kept = r; return r.X }

func FalsePreservation(x uint8) bool {
	y := x
	return use(Writer{}, Request{P: &y, Q: &y}) == x
}

func Escape(x uint8) uint8 { return use(Keeper{}, Request{X: x, P: &x}) }

type Identity struct{ Base uint8 }

func (e Identity) Value(r Request) uint8 {
	if r.P == r.Q {
		return 1
	}
	return 0
}

func EqualContents(x uint8) uint8 {
	y := x
	return use(Identity{}, Request{P: &x, Q: &y})
}

func SamePointer(x uint8) uint8 {
	return use(Identity{}, Request{P: &x, Q: &x})
}
