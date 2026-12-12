package qb_test

import (
	"fmt"
	"math/rand/v2"
	"runtime"
	"testing"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
	"github.com/nickethier/vergo/research/quint/tracks/qb-trace-validation/traceval"
)

// One spec time unit is leaseUnit of wall time. Short leases last one unit and
// are only observed after a sleep of two; long leases outlive every test.
const (
	leaseUnit  = 50 * time.Millisecond
	shortLease = leaseUnit
	longLease  = time.Hour
)

func units(d time.Duration) int { return int(d / leaseUnit) }

var leaseVariants = []struct {
	name    string
	variant lease.Variant
	valid   bool
}{
	{"Clean", lease.Clean, true},
	{"MutantUnfencedWrite", lease.MutantUnfencedWrite, false},
	{"MutantZombieRenew", lease.MutantZombieRenew, false},
	{"MutantBlindRelease", lease.MutantBlindRelease, false},
}

type leaseRig struct {
	tr *traceval.Trace
	c  *lease.Coordinator
}

func newLeaseRig(tr *traceval.Trace, v lease.Variant) *leaseRig {
	tr.Observe("Reset")
	return &leaseRig{tr, lease.NewVariant(v)}
}

func (r *leaseRig) acquire(owner string, ttl time.Duration) (l lease.Lease) {
	r.tr.Do(func() string {
		var ok bool
		l, ok = r.c.Acquire(owner, ttl)
		return traceval.Event("Acquire", owner, units(ttl), l.Token, ok)
	})
	return l
}

func (r *leaseRig) renewOp(owner string, token uint64, ttl time.Duration) func() string {
	return func() string {
		l, ok := r.c.Renew(owner, token, ttl)
		return traceval.Event("Renew", owner, token, units(ttl), l.Token, ok)
	}
}

func (r *leaseRig) releaseOp(owner string, token uint64) func() string {
	return func() string { return traceval.Event("Release", owner, token, r.c.Release(owner, token)) }
}

func (r *leaseRig) writeOp(token uint64, value int) func() string {
	return func() string { return traceval.Event("Write", token, value, r.c.Write(token, value)) }
}

func (r *leaseRig) snapshot() { r.tr.Observe("Snapshot", r.c.Snapshot()) }

// expire sleeps past a short lease's ttl and records the elapsed spec time.
func (r *leaseRig) expire() {
	time.Sleep(2 * leaseUnit)
	r.tr.Observe("Advance", 2)
}

// zombieRenew: an expired holder, then a stale-token holder, try to renew.
func zombieRenew(tr *traceval.Trace, v lease.Variant) {
	r := newLeaseRig(tr, v)
	old := r.acquire("owner", shortLease)
	r.expire()
	tr.Do(r.renewOp("owner", old.Token, longLease)) // expired: must fail
	current := r.acquire("owner", longLease)        // same owner name, newer token
	tr.Do(r.renewOp("owner", old.Token, longLease)) // stale token: must fail
	tr.Concurrently(r.renewOp("owner", current.Token, longLease), r.renewOp("owner", old.Token, longLease))
	r.snapshot()
}

// staleWrite: a delayed write with a superseded token, after and racing with the
// current holder's writes.
func staleWrite(tr *traceval.Trace, v lease.Variant, sequentialProbe bool) {
	r := newLeaseRig(tr, v)
	old := r.acquire("owner", shortLease)
	r.expire()
	current := r.acquire("other", longLease)
	if sequentialProbe {
		tr.Do(r.writeOp(current.Token, 20))
		tr.Do(r.writeOp(old.Token, 10)) // fenced: must fail
	}
	// Racing pair: "(old, current)" is a legal order when old happens to win, so
	// a fencing bug can hide behind a benign interleaving here.
	tr.Concurrently(r.writeOp(old.Token, 11), r.writeOp(current.Token, 30))
	r.snapshot()
}

// blindRelease: releases by someone who does not hold the lease.
func blindRelease(tr *traceval.Trace, v lease.Variant) {
	r := newLeaseRig(tr, v)
	old := r.acquire("owner", shortLease)
	r.expire()
	current := r.acquire("owner", longLease)
	tr.Do(r.releaseOp("owner", old.Token))        // right owner, stale token
	tr.Do(r.releaseOp("intruder", current.Token)) // wrong owner
	tr.Concurrently(r.releaseOp("intruder", 99), r.writeOp(current.Token, 5))
	r.snapshot()
	tr.Do(r.releaseOp("owner", current.Token)) // the real holder still can
	r.snapshot()
}

// contention: concurrent acquirers, then a holder churn with racing writers.
func contention(tr *traceval.Trace, v lease.Variant) {
	for range 8 {
		r := newLeaseRig(tr, v)
		var fns []func() string
		for i := range 5 {
			owner := fmt.Sprintf("n%d", i)
			fns = append(fns, func() string {
				l, ok := r.c.Acquire(owner, longLease)
				return traceval.Event("Acquire", owner, units(longLease), l.Token, ok)
			})
		}
		tr.Concurrently(fns...)
		r.snapshot()
	}
}

// stress: goroutines issue seeded random operations against one coordinator.
// goroutines*steps ops overlap heavily, which is what makes the Quint search grow.
func stress(tr *traceval.Trace, v lease.Variant, goroutines, steps, repeat int) {
	for rep := range repeat {
		r := newLeaseRig(tr, v)
		var fns []func() string
		for g := range goroutines {
			rng := rand.New(rand.NewPCG(uint64(rep), uint64(g)))
			owner := fmt.Sprintf("g%d", g)
			var token uint64
			fns = append(fns, func() string {
				for range steps {
					switch rng.IntN(4) {
					case 0:
						tr.Do(func() string {
							l, ok := r.c.Acquire(owner, longLease)
							if ok {
								token = l.Token
							}
							return traceval.Event("Acquire", owner, units(longLease), l.Token, ok)
						})
					case 1:
						tr.Do(r.renewOp(owner, token, longLease))
					case 2:
						tr.Do(r.releaseOp(owner, token))
					default:
						tr.Do(r.writeOp(max(token, uint64(rng.IntN(3))), rng.IntN(100)))
					}
				}
				return ""
			})
		}
		tr.Concurrently(fns...)
		r.snapshot()
	}
}

func TestLease(t *testing.T) {
	for _, tc := range leaseVariants {
		t.Run(tc.name, func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
			tr := new(traceval.Trace)
			zombieRenew(tr, tc.variant)
			staleWrite(tr, tc.variant, true)
			blindRelease(tr, tc.variant)
			contention(tr, tc.variant)
			stress(tr, tc.variant, 3, 4, 8)
			expect(t, tr, "lease", tc.valid)
		})
	}
}

// TestLeaseIsolated attributes each mutant to the narrowest probe, including
// the probe that cannot see it.
func TestLeaseIsolated(t *testing.T) {
	for _, tc := range []struct {
		name     string
		variant  lease.Variant
		scenario func(*traceval.Trace, lease.Variant)
		valid    bool
	}{
		{"UnfencedWrite/sequentialStaleWrite", lease.MutantUnfencedWrite, func(tr *traceval.Trace, v lease.Variant) { staleWrite(tr, v, true) }, false},
		{"ZombieRenew", lease.MutantZombieRenew, zombieRenew, false},
		{"BlindRelease", lease.MutantBlindRelease, blindRelease, false},
		{"Clean/stress", lease.Clean, func(tr *traceval.Trace, v lease.Variant) { stress(tr, v, 3, 4, 8) }, true},
		{"UnfencedWrite/stress", lease.MutantUnfencedWrite, func(tr *traceval.Trace, v lease.Variant) { stress(tr, v, 3, 4, 8) }, false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
			tr := new(traceval.Trace)
			tc.scenario(tr, tc.variant)
			expect(t, tr, "lease", tc.valid)
		})
	}
}

// TestLeaseSearchGrowth measures how the Quint search scales with overlap on a
// clean coordinator: every trace must still be permitted.
func TestLeaseSearchGrowth(t *testing.T) {
	for _, size := range [][2]int{{2, 4}, {3, 4}, {4, 4}, {4, 6}, {5, 6}} {
		t.Run(fmt.Sprintf("%dgoroutinesx%dops", size[0], size[1]), func(t *testing.T) {
			defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(8))
			tr := new(traceval.Trace)
			stress(tr, lease.Clean, size[0], size[1], 4)
			expect(t, tr, "lease", true)
		})
	}
}

// TestLeaseUnfencedRacingOnly: with only a racing (old, current) write pair, the
// mutant's outcome "both accepted" is a legal history of the clean code whenever
// the two calls overlap in real time and the old write could have gone first.
// It is rejected only when the current write finished before the old one began.
// Each trial is validated on its own so the miss rate is visible. This is a
// measurement, not an assertion: the rate depends on the scheduler.
func TestLeaseUnfencedRacingOnly(t *testing.T) {
	defer runtime.GOMAXPROCS(runtime.GOMAXPROCS(4))
	const trials = 8
	caught := 0
	for range trials {
		tr := new(traceval.Trace)
		staleWrite(tr, lease.MutantUnfencedWrite, false)
		if !tr.Check(t, "lease").Permitted {
			caught++
		}
	}
	t.Logf("MutantUnfencedWrite, racing pair only: caught in %d/%d trials, missed in %d", caught, trials, trials-caught)
}
