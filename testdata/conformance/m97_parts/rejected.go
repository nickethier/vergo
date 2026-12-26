package parts

import (
	"strings"
	"sync"
)

// These functions let two pointers reach the same struct, or hold the inner
// struct in a way that Vergo does not follow.

type Both struct{ A, B Cursor }

func (c *Cursor) from(o *Cursor) { c.At = o.At + 1; o.At = 0 }
func (c *Cursor) self() *Cursor  { return c }

func (b *Both) Copy()       { b.A.from(&b.B) }
func (b *Both) Same()       { b.A.from(&b.A) }
func (d *Decoder) Whole()   { d.In.whole(d) }
func (d *Decoder) Kept()    { kept = d.In.self() }
func (d *Decoder) Chosen()  { c := &d.In; c.next() }
func (d *Decoder) Changed() { move(&d.In) }

func (c *Cursor) whole(d *Decoder) { d.Count = 1; c.At = d.Count }

var kept *Cursor

func move(c *Cursor) { c.At++; c = &Cursor{}; c.At++ }

type Holder struct{ D *Decoder }

func (h *Holder) Next() byte { return h.D.In.next() }

type Text struct{ out strings.Builder }

func (t *Text) Add(s string) { t.out.WriteString(s) }

type Guarded struct {
	mu sync.Mutex
	n  int
}

func (g *Guarded) Try() bool { return g.mu.TryLock() }

func Element(ds []Decoder) byte { return ds[0].In.next() }

// Go does not say if it reads At before or after the call.
func Unordered(data []byte) (byte, int) {
	d := Decoder{In: Cursor{Data: data}}
	return d.In.next(), d.In.At
}
