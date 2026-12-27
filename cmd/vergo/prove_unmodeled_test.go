package main

import "testing"

// Structs with a logger, a hook, a channel and other fields without a model.
const unmodeledSource = `package mail

import "errors"

type Logger interface{ Print(string) }

type quiet struct{}

func (quiet) Print(string) {}

type Letter struct {
	To    string
	Grams int
	Meta  any
}

var (
	ErrTwice = errors.New("twice")
	ErrHeavy = errors.New("heavy")
)

type Office struct {
	log   Logger
	hook  func(Letter)
	stop  chan struct{}
	boxes map[string]Letter
	bag   []Letter
	limit int
	total int
}

func NewOffice(log Logger, limit int, hook func(Letter)) *Office {
	if log == nil {
		log = quiet{}
	}
	return &Office{log: log, hook: hook, stop: make(chan struct{}), boxes: map[string]Letter{}, limit: limit}
}

func (o *Office) Store(l Letter) error {
	if _, ok := o.boxes[l.To]; ok {
		return ErrTwice
	}
	if l.Grams > o.limit {
		return ErrHeavy
	}
	o.boxes[l.To] = l
	return nil
}

func (o *Office) Grams(to string) int { return o.boxes[to].Grams }

func (o *Office) Pack(l Letter) { o.bag = append(o.bag, l); o.total += l.Grams }

type Stamp struct{ Price, Count int }

type Option struct{ apply func(*Stamp) }

func Price(n int) Option { return Option{apply: func(s *Stamp) { s.Price = n }} }
func Double() Option     { return Option{func(s *Stamp) { s.Count *= 2 }} }

func NewStamp(opts ...Option) Stamp {
	s := Stamp{Price: 80, Count: 1}
	for _, o := range opts {
		if o.apply != nil {
			o.apply(&s)
		}
	}
	return s
}
`

// Each false rule fails for one number only.
const unmodeledTests = `package mail

func RuleStoredOnce(limit, grams int, to string) bool {
	o := NewOffice(nil, limit, func(Letter) { println(to) })
	if err := o.Store(Letter{To: to, Grams: grams, Meta: grams}); err != nil {
		return err == ErrHeavy && grams > limit
	}
	return o.Store(Letter{To: to}) == ErrTwice && o.Grams(to) == grams
}
func RulePacked(a, b Letter) bool {
	o := NewOffice(quiet{}, 1, nil)
	o.Pack(a)
	o.Pack(b)
	return len(o.bag) == 2 && o.bag[0].To == a.To && o.bag[1].Grams == b.Grams && o.total == a.Grams+b.Grams
}
func RuleStamp(n int) bool { return NewStamp(Double(), Option{}, Price(n)) == Stamp{n, 2} }
func RuleFalseStored(limit, grams int, to string) bool {
	o := NewOffice(nil, limit, nil)
	return o.Store(Letter{To: to, Grams: grams}) == nil || limit < 1000 || grams*grams != 15241578750190521
}
func RuleFalsePacked(a Letter) bool {
	o := NewOffice(nil, 1, nil)
	o.Pack(a)
	return o.bag[0].Grams*o.bag[0].Grams != 15241578750190521
}
func RuleFalseStamp(n int) bool { return n*n != 15241578750190521 || NewStamp(Price(n)).Price != n }
`

func TestUnmodeledFieldRules(t *testing.T) {
	proveRules(t, unmodeledSource, unmodeledTests, 6)
}
