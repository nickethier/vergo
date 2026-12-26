package sealed

// Another package can embed one of the types behind these interfaces. Vergo
// trusts that none does, and looks for one in this module.

// Plan is exported, so another package can embed it. The test files do.
type plan interface {
	Price() int64
	isPlan()
}
type Plan struct{ Cents int64 }

func (p Plan) Price() int64     { return p.Cents }
func (Plan) isPlan()            {}
func ExportedType(p plan) int64 { return p.Price() }

// Another package can embed an exported interface too.
type Fee interface {
	Amount() int64
	isFee()
}
type fee struct{}

func (fee) Amount() int64           { return 1 }
func (fee) isFee()                  {}
func ExportedInterface(f Fee) int64 { return f.Amount() }

type tax interface {
	Tax() int64
	isTax()
}
type tax1 struct{}

func (tax1) Tax() int64 { return 1 }
func (tax1) isTax()     {}

// Tax1 is another name for tax1.
type Tax1 = tax1

func ExportedAlias(t tax) int64 { return t.Tax() }

// Paid has a type whose method can panic.
type paid interface {
	Cents() int64
	isPaid()
}
type Card struct{ Limit int64 }
type Cash struct{}

func (c *Card) Cents() int64 { return c.Limit }
func (*Card) isPaid()        {}
func (Cash) Cents() int64    { return 100 }
func (Cash) isPaid()         {}

func Paid(p paid) int64 { return p.Cents() }

// Known calls the method where the type is known, which needs no trust.
func Known(p paid) int64 {
	if c, ok := p.(Cash); ok {
		p = c
		return p.Cents()
	}
	return 0
}
