package library

import "math/big"

// Fees has a map whose elements have no model here.
type Fees struct {
	By   map[string]*big.Int
	Base int
}

func (f Fees) Count() int { return len(f.By) + f.Base }

// Dues has one whose elements have no model anywhere.
type Dues struct {
	By   map[string]chan int
	Base int
}

func Pays(d *Dues, who string) bool {
	_, ok := d.By[who]
	return ok
}

type Bus struct {
	handlers map[string]func(string) error
	open     bool
}

func (b *Bus) Handles(topic string) bool {
	if !b.open {
		return false
	}
	_, ok := b.handlers[topic]
	return ok
}

// Waiting counts the odd keys.
func Waiting(m map[int]chan int) (int, int) {
	odd := 0
	for k := range m {
		if k%2 != 0 {
			odd++
		}
	}
	return odd, len(m)
}

func Extras(m map[string]any, name string) (int, bool) {
	_, ok := m[name]
	return len(m), ok
}
