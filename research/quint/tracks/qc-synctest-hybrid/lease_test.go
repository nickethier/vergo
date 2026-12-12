package hybrid

import (
	"fmt"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
)

type leaseCommand struct {
	Kind              string
	Token, TTL, Value itfInt
}

type leaseResult struct {
	OK            bool
	Token, Expiry itfInt
}

type leaseState struct {
	Now, Active, Next, StoreToken, StoreValue itfInt
	Owner                                     string
	HasStore                                  bool
	Result                                    leaseResult
}

type leaseDriver struct {
	c      *lease.Coordinator
	start  time.Time
	result leaseResult
}

func newLeaseDriver(v lease.Variant) *leaseDriver {
	return &leaseDriver{c: lease.NewVariant(v), start: time.Now()}
}

func (d *leaseDriver) step(label string, c leaseCommand) error {
	if label != c.Kind {
		return fmt.Errorf("lease label %q does not match command %q", label, c.Kind)
	}
	d.result = leaseResult{}
	var l lease.Lease
	token, ttl := uint64(c.Token), time.Duration(c.TTL)*time.Second
	switch c.Kind {
	case "init":
	case "tick":
		time.Sleep(ttl) // Virtual: both the driver and the unchanged fixture see this advance.
	case "acquire":
		l, d.result.OK = d.c.Acquire("a", ttl)
	case "expiredRenew", "staleRenew":
		l, d.result.OK = d.c.Renew("a", token, ttl)
	case "staleRelease":
		d.result.OK = d.c.Release("a", token)
	case "write", "staleWrite":
		d.result.OK = d.c.Write(token, int(c.Value))
	default:
		return fmt.Errorf("unknown lease action %q", c.Kind)
	}
	if l.Token != 0 {
		d.result.Token = itfInt(l.Token)
		d.result.Expiry = itfInt(l.ExpiresAt.Sub(d.start) / time.Second)
	}
	return nil
}

func (d *leaseDriver) snapshot() leaseState {
	s := d.c.Snapshot()
	var active uint64
	if s.HasActive {
		active = s.ActiveToken
	}
	return leaseState{
		Now: itfInt(time.Since(d.start) / time.Second), Active: itfInt(active), Owner: s.ActiveOwner,
		Next: itfInt(s.NextToken), StoreToken: itfInt(s.StoreMaxToken), StoreValue: itfInt(s.StoreValue),
		HasStore: s.StoreHasValue, Result: d.result,
	}
}
