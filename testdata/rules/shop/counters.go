package shop

import (
	"context"
	"fmt"
	"sync"
)

// A Rack keeps coats under a lock, up to a limit.
type Rack struct {
	mu    sync.Mutex
	coats map[string]int
	hooks int
}

func NewRack(hooks int) *Rack { return &Rack{coats: map[string]int{}, hooks: hooks} }

// Hang stores a coat under a ticket unless the rack is full.
func (r *Rack) Hang(ticket string, coat int) bool {
	r.mu.Lock()
	defer r.mu.Unlock()
	if len(r.coats) >= r.hooks {
		return false
	}
	r.coats[ticket] = coat
	return true
}

func (r *Rack) Find(ticket string) (int, bool) {
	r.mu.Lock()
	defer r.mu.Unlock()
	coat, ok := r.coats[ticket]
	return coat, ok
}

// Return gives a coat back and frees its hook.
func (r *Rack) Return(ticket string) (int, bool) {
	r.mu.Lock()
	defer r.mu.Unlock()
	coat, ok := r.coats[ticket]
	delete(r.coats, ticket)
	return coat, ok
}

// Guests remembers who has been greeted. The zero value is ready to use.
type Guests struct{ seen map[string]struct{} }

// Greet reports whether the guest is new.
func (g *Guests) Greet(name string) bool {
	if g.seen == nil {
		g.seen = make(map[string]struct{})
	}
	if _, ok := g.seen[name]; ok {
		return false
	}
	g.seen[name] = struct{}{}
	return true
}

// A Safe holds cash that several tills share.
type Safe struct {
	mu   sync.RWMutex
	cash int
}

// Pay takes n out of the safe if it has that much.
func (s *Safe) Pay(n int) bool {
	s.mu.Lock()
	defer s.mu.Unlock()
	if n < 0 || n > s.cash {
		return false
	}
	s.cash -= n
	return true
}

func (s *Safe) Cash() int {
	s.mu.RLock()
	defer s.mu.RUnlock()
	return s.cash
}

type SlipLine struct {
	Code string
	Qty  int
}

type Slip struct{ Lines []SlipLine }

// Add raises the quantity of a line with the same code, or adds the line.
func (s *Slip) Add(l SlipLine) {
	for i := range s.Lines {
		if s.Lines[i].Code == l.Code {
			s.Lines[i].Qty += l.Qty
			return
		}
	}
	s.Lines = append(s.Lines, l)
}

// Insist calls f up to n times and returns the last error.
func Insist(n int, f func() error) error {
	var err error
	for i := 0; i < n; i++ {
		if err = f(); err == nil {
			return nil
		}
	}
	return err
}

type Member struct {
	ID    int
	Level string
	Notes []string
}

type MemberStore interface {
	Load(ctx context.Context, id int) (*Member, error)
	Save(ctx context.Context, m *Member) error
}

type Club struct{ store MemberStore }

// Upgrade gives a member the gold level. It reports the level before.
func (c *Club) Upgrade(ctx context.Context, id int) (string, error) {
	m, err := c.store.Load(ctx, id)
	if err != nil {
		return "", fmt.Errorf("load member: %w", err)
	}
	if m == nil || m.Level == "gold" {
		return "gold", nil
	}
	before := m.Level
	m.Level = "gold"
	return before, c.store.Save(ctx, m)
}

// Renumber gives a member another number and returns it.
func (c *Club) Renumber(ctx context.Context, id, next int) (int, bool) {
	m, err := c.store.Load(ctx, id)
	if err != nil || m == nil {
		return 0, false
	}
	m.ID = next
	n := m.ID
	return n, c.store.Save(ctx, m) == nil
}
