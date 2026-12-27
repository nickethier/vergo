// Package unmodeled has structs with fields that Vergo does not model.
package unmodeled

import (
	"context"
	"errors"
	"net/http"
)

type Entry struct {
	Key  string
	Val  int
	Meta any
}

func (e *Entry) Mark(m any) int { e.Meta = m; e.Val++; return e.Val }

func sum(es []Entry) (n int) {
	for _, e := range es {
		n = n*2 + e.Val
	}
	return n
}

func Listed(a, b int) int {
	x, y := Entry{Val: a, Meta: b}, Entry{Key: "y", Val: b}
	es := []Entry{x, y, x}
	es[0], es[1] = es[1], es[0]
	es[2].Val++
	return sum(es)*3 + x.Val
}

func Filtered(a, b, limit int) int {
	var out []Entry
	for _, e := range []Entry{{Val: a, Meta: a}, {Val: b, Meta: "b"}} {
		if e.Val > limit {
			out = append(out, e)
		}
	}
	return len(out)*100 + sum(out)
}

type Desk struct {
	List []Entry
	By   map[string]Entry
	Done chan int
	N    int
}

func (d *Desk) Push(e Entry) int { d.List = append(d.List, e); d.N += e.Val; return len(d.List) }

var (
	ErrFull  = errors.New("full")
	ErrKnown = errors.New("known")
)

func (d *Desk) Keep(e Entry) error {
	if _, ok := d.By[e.Key]; ok {
		return ErrKnown
	}
	if len(d.By) >= d.N {
		return ErrFull
	}
	d.By[e.Key] = e
	return nil
}

func Pushed(a, b int) int {
	d := Desk{Done: make(chan int), N: 1}
	d.Push(Entry{Val: a, Meta: b})
	n := d.Push(Entry{Val: b})
	return n*1000 + d.N*10 + sum(d.List)
}

func Kept(a, b, limit int) (int, bool, bool) {
	d := Desk{By: map[string]Entry{}, N: limit}
	first := d.Keep(Entry{Key: string(rune('a' + a&1)), Val: a})
	second := d.Keep(Entry{Key: string(rune('a' + b&1)), Val: b, Meta: d.N})
	return d.By["a"].Val*10 + d.By["b"].Val, first == ErrFull, errors.Is(second, ErrKnown)
}

type Logger interface{ Print(string) }

type quiet struct{}

func (quiet) Print(string) {}

type Server struct {
	client *http.Client
	log    Logger
	ctx    context.Context
	hook   func() int
	name   string
	n      int
}

func NewServer(client *http.Client, ctx context.Context, log Logger, hook func() int, name string) *Server {
	if client == nil {
		client = http.DefaultClient
	}
	if log == nil {
		log = quiet{}
	}
	return &Server{client: client, log: log, ctx: ctx, hook: hook, name: name}
}

func (s *Server) Serve(n int) int { s.n += n; return s.n }

func Served(a, b int) int {
	calls, name := a, "main"
	s := NewServer(nil, context.Background(), nil, func() int { calls++; return len(name) }, "srv")
	s.Serve(a)
	s.hook = func() int { return b }
	return s.Serve(b)*10 + len(s.name)
}

func Marked(a, b int) (int, int) {
	e := Entry{Val: a}
	e.Mark(b)
	other := e
	other.Mark("text")
	return e.Mark(nil), other.Val
}

type Box struct{ Low, High int }

type Option struct{ apply func(*Box) }

func between(low, high int) Option { return Option{apply: func(b *Box) { b.Low, b.High = low, high }} }
func turned() Option               { return Option{func(b *Box) { b.Low, b.High = b.High, b.Low }} }

func NewBox(opts ...Option) Box {
	b := Box{High: 1}
	for _, o := range opts {
		if o.apply != nil {
			o.apply(&b)
		}
	}
	return b
}

func Boxed(a, b int) (int, int) {
	var none Option
	x := NewBox(between(a, b), none, turned(), Option{})
	return x.Low, x.High
}

type Totals struct{ N int }

// Each pass has its own e, also beside writes to the receiver.
func (t *Totals) Add(es []Entry) int {
	most := 0
	for _, e := range es {
		e.Val++
		if t.N += e.Val; e.Val > most {
			most = e.Val
		}
	}
	return most
}

func Totalled(a, b int) int {
	es := []Entry{{Val: a}, {Val: b, Meta: a}}
	var t Totals
	most := t.Add(es)
	return most*100 + t.N*10 + sum(es)
}

// Watched holds pointers, which only its options see.
type Watched struct {
	log   Logger
	desk  *Desk
	Count int
}

func WithLogger(l Logger) func(*Watched) { return func(w *Watched) { w.log = l } }
func WithDesk(d *Desk) func(*Watched)    { return func(w *Watched) { w.desk = d; w.Count *= 2 } }

func NewWatched(n int, opts ...func(*Watched)) Watched {
	w := Watched{Count: n}
	for _, o := range opts {
		o(&w)
	}
	return w
}

// Mute writes only to a field without a model.
func (w *Watched) Mute() { w.log = nil }

func Watch(a, b int) int {
	x := NewWatched(a, WithDesk(nil), WithLogger(quiet{}), WithDesk(&Desk{N: 60 / b}))
	y := NewWatched(b, WithLogger(nil), WithDesk(nil))
	y.Mute()
	return x.Count*100 + y.Count
}
