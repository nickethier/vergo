package core

import "testing"

// A map in a struct can have a model and yet lead to a type that has none. Scan
// must not reject a method for that if it never reads the map.
func TestSignatureWithUnreadMap(t *testing.T) {
	dir := writeModule(t, map[string]string{
		"pool.go": `package pool

import "context"

type Pool struct {
	ctx   context.Context
	size  int
	peers map[string]*Peer
}

type Peer struct {
	done  chan int
	pools map[string]*Pool
}

func (p *Pool) Ctx() context.Context { return p.ctx }
func (p *Pool) Size() int             { return p.size }
func Same(p *Pool) *Pool              { return p }
`,
	})
	report, err := Discover(dir)
	if err != nil {
		t.Fatal(err)
	}
	for _, s := range report.Packages[0].Symbols {
		if s.Blocker != nil {
			t.Errorf("%s: %s", s.Selector, s.Blocker.Message)
		}
	}
}
