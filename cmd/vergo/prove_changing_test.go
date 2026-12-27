package main

import "testing"

// Objects whose methods take a lock and write to a map in a field.
const changingSource = `package depot

import "sync"

type Rack struct {
	mu    sync.Mutex
	coats map[string]int
	hooks int
}

func (r *Rack) Hang(ticket string, coat int) bool {
	r.mu.Lock()
	defer r.mu.Unlock()
	if len(r.coats) >= r.hooks {
		return false
	}
	r.coats[ticket] = coat
	return true
}

func (r *Rack) Find(ticket string) int {
	r.mu.Lock()
	defer r.mu.Unlock()
	return r.coats[ticket]
}

func (r *Rack) Return(ticket string) { delete(r.coats, ticket) }

func (r *Rack) Ready() {
	if r.coats == nil {
		r.coats = map[string]int{}
	}
}
`

// Each false rule fails for one number only.
const changingTests = `package depot

func RuleFindsLast(r Rack, ticket string, coat int) bool {
	return r.coats == nil || !r.Hang(ticket, coat) || r.Find(ticket) == coat
}
func RuleOthersStay(r Rack, a, b string, coat int) bool {
	r.Ready()
	before := r.Find(b)
	r.Hang(a, coat)
	return a == b || r.Find(b) == before
}
func RuleReturned(r Rack, ticket string) bool {
	r.Return(ticket)
	return r.Find(ticket) == 0
}
func RuleReadyKeeps(r Rack, ticket string) bool {
	before := r.Find(ticket)
	r.Ready()
	return r.coats != nil && r.Find(ticket) == before
}
func RuleFalseNilRack(r Rack, coat int) bool {
	r.coats = nil
	return coat*coat != 15241578750190521 || r.Hang("a", coat) || true
}
func RuleFalseStays(r Rack, a string, coat int) bool {
	r.Ready()
	before := r.Find(a)
	return !r.Hang(a, coat) || coat*coat != 15241578750190521 || r.Find(a) == before
}
func RuleFalseLeaves(r Rack, a string, coat int) bool {
	r.Return(a)
	return r.Find(a) != 0 || coat*coat != 15241578750190521
}
`

func TestChangingObjectRules(t *testing.T) {
	proveRules(t, changingSource, changingTests, 7)
}
