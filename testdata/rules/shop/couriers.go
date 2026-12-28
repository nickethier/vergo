package shop

import (
	"context"
	"errors"
	"log/slog"
)

// Bundle carries a label of any kind, which only its courier looks at.
type Bundle struct {
	To    string
	Grams int
	Label any
}

var (
	ErrBundleTwice = errors.New("a bundle for this address is already on board")
	ErrVanFull     = errors.New("the van is full")
)

// Van keeps a context, a logger, a hook and a channel next to the bundles.
type Van struct {
	ctx     context.Context
	log     *slog.Logger
	onStop  func(Bundle)
	done    chan struct{}
	byHouse map[string]Bundle
	order   []Bundle
	limit   int
	grams   int
}

func NewVan(ctx context.Context, log *slog.Logger, limit int, onStop func(Bundle)) *Van {
	if ctx == nil {
		ctx = context.Background()
	}
	return &Van{ctx: ctx, log: log, onStop: onStop, done: make(chan struct{}), byHouse: map[string]Bundle{}, limit: limit}
}

// Load refuses a second bundle for one address, and more weight than the limit.
func (v *Van) Load(p Bundle) error {
	if _, ok := v.byHouse[p.To]; ok {
		return ErrBundleTwice
	}
	if p.Grams > v.limit-v.grams {
		return ErrVanFull
	}
	v.byHouse[p.To] = p
	v.grams += p.Grams
	return nil
}

// Queue notes the order of the stops.
func (v *Van) Queue(p Bundle) { v.order = append(v.order, p) }

// Trip is how a van drives. A TripOption changes one part of it.
type Trip struct {
	Stops int
	Tolls bool
	Log   *slog.Logger
}

type TripOption struct{ apply func(*Trip) }

func WithStops(n int) TripOption {
	return TripOption{func(r *Trip) { r.Stops = min(max(n, 1), 200) }}
}
func WithoutTolls() TripOption            { return TripOption{func(r *Trip) { r.Tolls = false }} }
func WithLog(log *slog.Logger) TripOption { return TripOption{func(r *Trip) { r.Log = log }} }

func NewTrip(opts ...TripOption) Trip {
	r := Trip{Stops: 20, Tolls: true}
	for _, o := range opts {
		if o.apply != nil {
			o.apply(&r)
		}
	}
	return r
}
