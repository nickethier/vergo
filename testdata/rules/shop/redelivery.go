package shop

import (
	"errors"
	"math/rand/v2"
	"time"
)

// A parcel that nobody takes goes out again. The pauses between the attempts have
// a random part, so that not all vans come back at once.

var ErrNoAttempts = errors.New("no attempts left")

type pause interface {
	wait(attempt int) time.Duration
}

type evenPause struct{ of time.Duration }

func (p *evenPause) wait(int) time.Duration { return p.of }

// spreadPause waits at least low and less than high.
type spreadPause struct{ low, high time.Duration }

func (p *spreadPause) wait(int) time.Duration {
	return p.low + rand.N(p.high-p.low)
}

type Redelivery struct {
	pause
	attempts int
	most     int
	onGiveUp func(attempts int)
	rest     time.Duration
}

type RedeliveryPlan struct {
	Low, High time.Duration
	Most      int
}

func (p RedeliveryPlan) apply(r *Redelivery) error {
	if p.Low <= 0 || p.High < p.Low {
		return ErrNoInterval
	}
	if p.Low == p.High {
		r.pause = &evenPause{of: p.Low}
	} else {
		r.pause = &spreadPause{low: p.Low, high: p.High}
	}
	r.most = p.Most
	return nil
}

// RedeliveryPause returns the pause after some failed attempts.
func RedeliveryPause(p RedeliveryPlan, failed int) (time.Duration, error) {
	r := &Redelivery{attempts: failed}
	if err := p.apply(r); err != nil {
		return 0, err
	}
	if r.attempts >= r.most {
		return 0, ErrNoAttempts
	}
	return r.wait(r.attempts), nil
}

// DrawWinner returns the place of one of the customers who take part.
func DrawWinner(names []string) (int, bool) {
	if len(names) == 0 {
		return 0, false
	}
	return rand.IntN(len(names)), true
}

// IsSampled says for a share of the parcels that someone checks their weight.
func IsSampled(share float64) bool { return rand.Float64() < share }
