package sealed

// Vergo cannot list the types behind these interfaces, or one of the types has
// no model.

type toll interface {
	Toll() int64
	isToll()
}
type toll1 struct{}

func (toll1) Toll() int64 { return 1 }
func (toll1) isToll()     {}

// Road gets isToll from its field. The package cheap embeds it.
type Road struct{ toll1 }

func ExportedField(t toll) int64 { return t.Toll() }

type duty interface {
	Duty() int64
	isDuty()
}
type duty1 struct{}

func (duty1) Duty() int64 { return 1 }
func (duty1) isDuty()     {}
func newDuty() duty {
	type local struct{ duty1 }
	return local{}
}
func LocalType(d duty) int64 { return d.Duty() }

type rent interface {
	Rent() int64
	isRent()
}
type rent1 struct{}

func (rent1) Rent() int64 { return 1 }
func (rent1) isRent()     {}

var unnamed rent = struct{ rent1 }{}

func UnnamedType(r rent) int64 { return r.Rent() }

type list interface {
	Len() int
	isList()
}
type list1[T any] struct{ items []T }

func (l list1[T]) Len() int  { return len(l.items) }
func (list1[T]) isList()     {}
func GenericType(l list) int { return l.Len() }

// Anyone can write a type for open, although its own name is unexported.
type open interface{ Open() bool }

func NoUnexportedMethod(o open) bool { return o.Open() }

// neg holds an expression inside an expression.
type expr interface{ eval() int64 }
type lit struct{ n int64 }
type neg struct{ x expr }

func (l lit) eval() int64    { return l.n }
func (n neg) eval() int64    { return -n.x.eval() }
func Recursive(e expr) int64 { return e.eval() }

type job interface{ run() int64 }
type base struct{ n int64 }
type night struct{ base }

func (b base) run() int64  { return b.n }
func Promoted(j job) int64 { return j.run() }
func MethodValue(s shape) int64 {
	f := s.Area
	return f()
}
