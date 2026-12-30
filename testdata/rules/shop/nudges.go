package shop

import (
	"context"
	"errors"
	"log/slog"
	"time"
)

// Nudges for orders that nobody paid. A nudge holds the interface that
// says when it goes out next, and the methods of the struct behind it.

var (
	ErrNoInterval = errors.New("nudge without an interval")
	ErrNoLimit    = errors.New("nudge without a limit")
	ErrQuiet      = errors.New("quiet hours do not fit into a day")
)

type rhythm interface {
	after(last time.Time, sent int) time.Time
}

// steadyRhythm sends a nudge at a fixed interval.
type steadyRhythm struct {
	interval time.Duration
}

func (r *steadyRhythm) after(last time.Time, _ int) time.Time {
	return last.Add(r.interval)
}

// slowingRhythm waits longer with each nudge, up to a limit.
type slowingRhythm struct {
	first, limit time.Duration
}

func (r *slowingRhythm) after(last time.Time, sent int) time.Time {
	wait := r.first
	for range min(sent, 16) {
		if wait >= r.limit/2 {
			return last.Add(r.limit)
		}
		wait *= 2
	}
	return last.Add(wait)
}

type Nudge struct {
	rhythm

	ctx      context.Context
	log      *slog.Logger
	onSend   func(order string, sent int)
	order    string
	sent     int
	limit    int
	lastSent time.Time
	stop     time.Time
	extra    any
}

type SteadyNudge struct {
	Every time.Duration
	Limit int
}

func (s SteadyNudge) setup(r *Nudge, _ *time.Location, now time.Time) error {
	if s.Every <= 0 {
		return ErrNoInterval
	}
	if s.Limit <= 0 {
		return ErrNoLimit
	}
	r.rhythm = &steadyRhythm{interval: s.Every}
	r.limit = s.Limit
	r.stop = now.Add(24 * time.Hour)
	return nil
}

type SlowingNudge struct {
	First, Limit time.Duration
}

func (s SlowingNudge) setup(r *Nudge, _ *time.Location, _ time.Time) error {
	if s.First <= 0 || s.Limit < s.First {
		return ErrNoInterval
	}
	r.rhythm = &slowingRhythm{first: s.First, limit: s.Limit}
	r.limit = 5
	return nil
}

// Next returns when the nudge goes out again, and false if it does not.
func (r *Nudge) Next() (time.Time, bool) {
	if r.rhythm == nil || r.sent >= r.limit {
		return time.Time{}, false
	}
	next := r.after(r.lastSent, r.sent)
	if !r.stop.IsZero() && next.After(r.stop) {
		return time.Time{}, false
	}
	return next, true
}

// A parcel's price depends on the tariff that its weight and target lead to.

type tariff interface {
	Cents(grams int) int
}

type flatTariff struct{ cents int }

func (t *flatTariff) Cents(int) int { return t.cents }

type stepTariff struct{ base, perKilo, free int }

func (t stepTariff) Cents(grams int) int {
	if grams <= t.free {
		return t.base
	}
	return t.base + (grams-t.free+999)/1000*t.perKilo
}

type Freight struct {
	tariff
	Grams   int
	Express bool
	notes   []string
	track   chan string
}

var ErrTooHeavy = errors.New("too heavy")

func (s *Freight) chooseTariff(abroad bool) error {
	switch {
	case s.Grams <= 0 || s.Grams > 30_000:
		return ErrTooHeavy
	case abroad:
		s.tariff = stepTariff{base: 900, perKilo: 350, free: 500}
	case s.Grams <= 1000:
		s.tariff = &flatTariff{cents: 390}
	default:
		s.tariff = stepTariff{base: 490, perKilo: 60, free: 1000}
	}
	return nil
}

// FreightCents returns the price of a shipment with all surcharges.
func FreightCents(grams int, abroad, express bool) (int, error) {
	s := &Freight{Grams: grams, Express: express, track: make(chan string, 1)}
	if err := s.chooseTariff(abroad); err != nil {
		return 0, err
	}
	cents := s.Cents(s.Grams)
	if s.Express {
		s.notes = append(s.notes, "express")
		cents += max(cents/2, 500)
	}
	return cents, nil
}

// StartNudge makes the nudge for an order.
func StartNudge(ctx context.Context, log *slog.Logger, order string, every time.Duration, slow bool, now time.Time) (*Nudge, error) {
	r := &Nudge{ctx: ctx, log: log, order: order, lastSent: now}
	var err error
	if slow {
		err = SlowingNudge{First: every, Limit: 8 * every}.setup(r, time.UTC, now)
	} else {
		err = SteadyNudge{Every: every, Limit: 3}.setup(r, time.UTC, now)
	}
	if err != nil {
		return nil, err
	}
	return r, nil
}
