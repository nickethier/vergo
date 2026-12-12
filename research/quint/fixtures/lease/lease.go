// Package lease implements C3: a single-node TTL lease coordinator with
// monotonic fencing tokens and a fenced resource store using standard time.Now.
package lease

import (
	"sync"
	"time"
)

// Lease represents a granted lease with a strictly increasing fencing token.
type Lease struct {
	Owner     string
	Token     uint64
	ExpiresAt time.Time
}

// Variant selects the clean implementation or a seeded negative control.
type Variant int

const (
	Clean Variant = iota
	// MutantUnfencedWrite allows stale tokens to overwrite newer fenced writes.
	MutantUnfencedWrite
	// MutantZombieRenew renews based on owner name without checking token or expiry.
	MutantZombieRenew
	// MutantBlindRelease clears the active lease without checking owner/token ownership.
	MutantBlindRelease
)

// State is a race-free snapshot of observable coordinator and store state.
type State struct {
	HasActive     bool
	ActiveOwner   string
	ActiveToken   uint64
	NextToken     uint64
	StoreHasValue bool
	StoreValue    int
	StoreMaxToken uint64
}

// Coordinator manages a single exclusive TTL lease and a fenced value store.
type Coordinator struct {
	mu            sync.Mutex
	nextToken     uint64
	current       *Lease
	storeHasValue bool
	storeValue    int
	storeMaxToken uint64
	variant       Variant
}

// New creates a clean Coordinator.
func New() *Coordinator {
	return NewVariant(Clean)
}

// NewVariant creates a Coordinator running the selected variant.
func NewVariant(v Variant) *Coordinator {
	return &Coordinator{variant: v}
}

// Acquire grants an exclusive lease for ttl if no unexpired lease is active.
func (c *Coordinator) Acquire(owner string, ttl time.Duration) (Lease, bool) {
	if owner == "" || ttl <= 0 {
		return Lease{}, false
	}
	c.mu.Lock()
	defer c.mu.Unlock()

	now := time.Now()
	if c.current != nil && now.Before(c.current.ExpiresAt) {
		return Lease{}, false
	}
	c.nextToken++
	l := Lease{
		Owner:     owner,
		Token:     c.nextToken,
		ExpiresAt: now.Add(ttl),
	}
	c.current = &l
	return l, true
}

// Renew extends an active unexpired lease held by (owner, token).
func (c *Coordinator) Renew(owner string, token uint64, ttl time.Duration) (Lease, bool) {
	if owner == "" || token == 0 || ttl <= 0 {
		return Lease{}, false
	}
	c.mu.Lock()
	defer c.mu.Unlock()

	now := time.Now()
	if c.current == nil {
		return Lease{}, false
	}
	if c.variant == MutantZombieRenew {
		// Seeded defect C3-M2: ignores expiry and token check when owner matches.
		if c.current.Owner != owner {
			return Lease{}, false
		}
		c.current.ExpiresAt = now.Add(ttl)
		return *c.current, true
	}
	if c.current.Owner != owner || c.current.Token != token || !now.Before(c.current.ExpiresAt) {
		return Lease{}, false
	}
	c.current.ExpiresAt = now.Add(ttl)
	return *c.current, true
}

// Release relinquishes the active lease if held by (owner, token).
func (c *Coordinator) Release(owner string, token uint64) bool {
	if owner == "" || token == 0 {
		return false
	}
	c.mu.Lock()
	defer c.mu.Unlock()

	if c.current == nil {
		return false
	}
	if c.variant == MutantBlindRelease {
		// Seeded defect C3-M3: clears active lease without checking owner/token match.
		c.current = nil
		return true
	}
	if c.current.Owner != owner || c.current.Token != token {
		return false
	}
	c.current = nil
	return true
}

// Write performs a fenced write to the protected store.
// Clean accepts only monotonic tokens (token >= storeMaxToken).
func (c *Coordinator) Write(token uint64, value int) bool {
	if token == 0 {
		return false
	}
	c.mu.Lock()
	defer c.mu.Unlock()

	if c.variant == MutantUnfencedWrite {
		// Seeded defect C3-M1: omits monotonic fencing token check.
		c.storeHasValue = true
		c.storeValue = value
		if token > c.storeMaxToken {
			c.storeMaxToken = token
		}
		return true
	}
	if token < c.storeMaxToken {
		return false
	}
	c.storeHasValue = true
	c.storeValue = value
	c.storeMaxToken = token
	return true
}

// Snapshot returns observable state at time.Now().
func (c *Coordinator) Snapshot() State {
	c.mu.Lock()
	defer c.mu.Unlock()

	now := time.Now()
	st := State{
		NextToken:     c.nextToken,
		StoreHasValue: c.storeHasValue,
		StoreValue:    c.storeValue,
		StoreMaxToken: c.storeMaxToken,
	}
	if c.current != nil && now.Before(c.current.ExpiresAt) {
		st.HasActive = true
		st.ActiveOwner = c.current.Owner
		st.ActiveToken = c.current.Token
	}
	return st
}
