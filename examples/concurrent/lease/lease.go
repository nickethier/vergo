// Package lease is a single-node TTL lease coordinator with fencing tokens.
//
// A client that acquires the lease receives a token that increases with every
// grant. The store behind the coordinator rejects writes carrying a token older
// than the newest one it accepted, so a client whose lease expired cannot
// overwrite data written by its successor.
package lease

import (
	"errors"
	"sync"
	"time"
)

// Variant selects clean behavior or a deliberately broken one. The defects exist
// so tests can prove that the model-based harness notices each class of bug.
type Variant int

const (
	// Clean is the correct coordinator.
	Clean Variant = iota
	// DefectUnfencedWrite accepts writes whose token is older than the store's fence.
	DefectUnfencedWrite
	// DefectZombieRenew lets a holder renew a lease that has already expired.
	DefectZombieRenew
	// DefectBlindRelease frees the lease for any caller, whatever its identity or token.
	DefectBlindRelease
)

var (
	// ErrHeld means another client holds an unexpired lease.
	ErrHeld = errors.New("lease: held by another client")
	// ErrNotHolder means the caller does not hold a valid lease.
	ErrNotHolder = errors.New("lease: caller does not hold the lease")
	// ErrStaleToken means the store's fence rejected the write.
	ErrStaleToken = errors.New("lease: stale fencing token")
)

// Snapshot is the coordinator state that tests compare against the model.
type Snapshot struct {
	Holder     string
	Expiry     time.Time
	Token      int64
	StoreToken int64
	StoreValue int64
	// Accepted lists the token of every accepted write, in order.
	Accepted []int64
	Rejected int64
}

// Coordinator grants one lease at a time and fences the store behind it.
// Time comes from time.Now, so tests control it with testing/synctest.
type Coordinator struct {
	variant Variant
	ttl     time.Duration

	mu sync.Mutex
	s  Snapshot
}

// New returns a coordinator whose leases last ttl.
func New(ttl time.Duration, variant Variant) *Coordinator {
	return &Coordinator{variant: variant, ttl: ttl, s: Snapshot{Accepted: []int64{}}}
}

func (c *Coordinator) expired(now time.Time) bool { return !now.Before(c.s.Expiry) }

// valid reports whether client holds an unexpired lease under token.
func (c *Coordinator) valid(client string, token int64, now time.Time) bool {
	return c.s.Holder == client && c.s.Token == token && !c.expired(now)
}

// Acquire grants the lease if it is free or expired and returns its fencing token.
func (c *Coordinator) Acquire(client string) (int64, error) {
	c.mu.Lock()
	defer c.mu.Unlock()
	now := time.Now()
	if c.s.Holder != "" && !c.expired(now) {
		return 0, ErrHeld
	}
	c.s.Token++
	c.s.Holder = client
	c.s.Expiry = now.Add(c.ttl)
	return c.s.Token, nil
}

// Renew extends a valid lease by the full ttl.
func (c *Coordinator) Renew(client string, token int64) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	now := time.Now()
	ok := c.valid(client, token, now)
	if c.variant == DefectZombieRenew {
		ok = c.s.Holder == client && c.s.Token == token
	}
	if !ok {
		return ErrNotHolder
	}
	c.s.Expiry = now.Add(c.ttl)
	return nil
}

// Release gives the lease up. The expiry stays as recorded.
func (c *Coordinator) Release(client string, token int64) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.variant == DefectBlindRelease {
		c.s.Holder = ""
		return nil
	}
	if c.s.Holder != client || c.s.Token != token {
		return ErrNotHolder
	}
	c.s.Holder = ""
	return nil
}

// Write stores value if token is at least the newest token the store has accepted.
func (c *Coordinator) Write(token, value int64) error {
	c.mu.Lock()
	defer c.mu.Unlock()
	if token < c.s.StoreToken && c.variant != DefectUnfencedWrite {
		c.s.Rejected++
		return ErrStaleToken
	}
	c.s.StoreToken, c.s.StoreValue = token, value
	c.s.Accepted = append(c.s.Accepted, token)
	return nil
}

// Snapshot returns a copy of the coordinator state.
func (c *Coordinator) Snapshot() Snapshot {
	c.mu.Lock()
	defer c.mu.Unlock()
	s := c.s
	s.Accepted = append([]int64{}, s.Accepted...)
	return s
}
