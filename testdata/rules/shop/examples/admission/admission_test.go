package admission

import (
	"errors"
	"sync"
)

var errDup = errors.New("dup")

type cfg struct{ a, b, c, d, e, f, g int }
type entry struct {
	parent, root string
	depth        int
	active       bool
}
type counts struct{ active, total int }
type Reg struct {
	mu     sync.Mutex
	cfg    cfg
	items  map[string]entry
	totals map[string]counts
	active map[string]int
}

func NewReg(c cfg) *Reg {
	return &Reg{cfg: c, items: make(map[string]entry), totals: make(map[string]counts), active: make(map[string]int)}
}
func (r *Reg) Admit(parent, id string) error {
	r.mu.Lock()
	defer r.mu.Unlock()
	if e, ok := r.items[id]; ok {
		if e.parent != parent {
			return errDup
		}
		return nil
	}
	r.items[id] = entry{parent: parent, root: parent, depth: 1, active: true}
	c := r.totals[parent]
	c.active++
	c.total++
	r.totals[parent] = c
	r.active[parent]++
	return nil
}
func RuleRegIdempotent(a int, parent, id, other string) bool {
	r := NewReg(cfg{a: a})
	return r.Admit(parent, id) == nil && r.Admit(parent, id) == nil && (other == parent || r.Admit(other, id) == errDup)
}
