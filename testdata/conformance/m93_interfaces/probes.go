// Package variants has functions that look at the type of a value behind an
// interface.
package variants

import (
	"bytes"
	"io"
)

// Class tells some types apart.
func Class(v any) int {
	switch v.(type) {
	case nil:
		return 0
	case int32:
		return 1
	case string:
		return 2
	}
	return -1
}

// Classes passes values of known types to Class.
func Classes(n int32, s string, f bool) int { return 100*Class(n) + 10*Class(s) + Class(f) }

// Size measures a value. Text and *Text are different types.
func Size(v any) int {
	switch x := v.(type) {
	case string:
		return len(x)
	case []int32:
		return len(x)
	case Text:
		return len(x.S) + 1
	case *Text:
		if x == nil {
			return -1
		}
		return len(x.S) + 2
	case int64, uint8:
		return 8
	}
	return 0
}

// Must panics unless v holds an int64.
func Must(v any) int64 { return v.(int64) }

// Or returns the number in v, or other.
func Or(v any, other int64) int64 {
	if n, ok := v.(int64); ok {
		return n
	}
	return other
}

// Body can only be a type of this package, or one that embeds such a type.
type Body interface{ body() }

type Text struct{ S string }
type Number struct {
	N     int64
	Label string
}
type Empty struct{}

func (*Text) body()   {}
func (*Number) body() {}
func (Empty) body()   {}

// Message holds one of several types, like a oneof of protobuf.
type Message struct {
	ID   int64
	Body Body
}

func (m *Message) GetBody() Body {
	if m != nil {
		return m.Body
	}
	return nil
}

func (m *Message) GetText() string {
	if m != nil {
		if x, ok := m.Body.(*Text); ok {
			return x.S
		}
	}
	return ""
}

// First reads through a nil pointer unless v is a *Text.
func First(v any) string {
	x, _ := v.(*Text)
	return x.S
}

func (m *Message) GetNumber() *Number {
	if x, ok := m.GetBody().(*Number); ok {
		return x
	}
	return nil
}

// Cost panics on a nil *Text or *Number.
func Cost(m Message) int64 {
	switch b := m.Body.(type) {
	case *Text:
		return int64(len(b.S))
	case *Number:
		return b.N
	case Empty:
		return 0
	}
	return -1
}

func NewText(id int64, s string) *Message { return &Message{ID: id, Body: &Text{S: s}} }

// Pick returns one of two types, or nil.
func Pick(n int64) Body {
	if n > 0 {
		return &Number{N: n}
	}
	if n < 0 {
		return Empty{}
	}
	return nil
}

// Picked looks at the result of Pick.
func Picked(n int64) int64 { return Cost(Message{Body: Pick(n)}) }

// Texts adds up a list of messages in a loop.
func Texts(ms []Message) int {
	n := 0
	for _, m := range ms {
		if x, ok := m.Body.(*Text); ok && x != nil {
			n += len(x.S)
		}
	}
	return n
}

// Last keeps an interface from one pass to the next.
func Last(bs []Body) Body {
	var last Body
	for _, b := range bs {
		if b != nil {
			last = b
		}
	}
	return last
}

type Shape interface{ Area() int64 }
type Square struct{ Side int64 }
type Rect struct{ W, H int64 }

func (s Square) Area() int64 { return s.Side * s.Side }
func (r *Rect) Area() int64  { return r.W * r.H }

// Area calls a method where the type is known.
func Area(s Shape) int64 {
	switch s.(type) {
	case Square, *Rect:
		if _, ok := s.(Square); ok {
			return s.Area()
		}
		return 0
	}
	return -1
}

// Known calls a method on a value of its own.
func Known(n int64) int64 {
	var s Shape = Square{n}
	return s.Area()
}

// NilCall panics.
func NilCall() int64 {
	var s Shape
	return s.Area()
}

// Expr can hold itself. Vergo skips the fields that lead back.
type Expr interface{ expr() }
type Lit struct{ N int64 }
type Add struct {
	Op   string
	L, R Expr
}

func (Lit) expr() {}
func (Add) expr() {}

func Literal(e Expr) (int64, bool) {
	switch x := e.(type) {
	case Lit:
		return x.N, true
	case Add:
		return 0, x.Op == "+"
	}
	return 0, false
}

// Block keeps a reader that it does not use here.
type Block struct{ r io.Reader }

func NewBlock(r io.Reader) *Block { return &Block{r: r} }
func (b *Block) Ready() bool      { return b != nil && b.r != nil }
func Reads(d []byte) bool         { return NewBlock(bytes.NewReader(d)).Ready() }
