package forward_test

import (
	"encoding/json"
	"fmt"
	"strconv"
	"time"

	"github.com/nickethier/vergo/research/quint/fixtures/lease"
	"github.com/nickethier/vergo/research/quint/fixtures/transfer"
	"github.com/nickethier/vergo/research/quint/tracks/qa-forward-mbt/itf"
)

type transferDriver struct {
	variant transfer.Variant
	ledger  *transfer.Ledger
	phase   int
	ok      bool
}

type transferState struct {
	Phase     int               `json:"phase"`
	A         uint64            `json:"a"`
	B         uint64            `json:"b"`
	Reserved  uint64            `json:"reserved"`
	Pending   map[string]uint64 `json:"pending"`
	Committed map[string]bool   `json:"committed"`
	OK        bool              `json:"ok"`
}

func (d *transferDriver) Reset(itf.Picks) error {
	*d = transferDriver{variant: d.variant, ledger: transfer.NewVariant(5, ^uint64(0)-3, d.variant)}
	return nil
}

func (d *transferDriver) Step(action string, picks itf.Picks) error {
	switch action {
	case "reserve":
		d.ok = d.ledger.Reserve("a", 2)
	case "contend":
		amount, err := uintPick(picks, "amount")
		if err != nil {
			return err
		}
		d.ok = d.ledger.Reserve("b", amount)
	case "abort":
		d.ok = d.ledger.Abort("a")
	case "commit", "retry":
		d.ok = d.ledger.Commit("a")
	case "overflow":
		d.ok = d.ledger.Reserve("overflow", 2)
	default:
		return fmt.Errorf("unknown transfer action %q", action)
	}
	d.phase++
	return nil
}

func (d *transferDriver) Snapshot() transferState {
	s := d.ledger.Snapshot()
	return transferState{d.phase, s.Pool.A, s.Pool.B, s.Reserved, s.Pending, s.Committed, d.ok}
}

type leaseDriver struct {
	variant           lease.Variant
	coordinator       *lease.Coordinator
	phase             int
	ok                bool
	token, firstToken uint64
}

type leaseState struct {
	Phase         int    `json:"phase"`
	HasActive     bool   `json:"hasActive"`
	ActiveOwner   string `json:"activeOwner"`
	ActiveToken   uint64 `json:"activeToken"`
	NextToken     uint64 `json:"nextToken"`
	StoreHasValue bool   `json:"storeHasValue"`
	StoreValue    int    `json:"storeValue"`
	StoreMaxToken uint64 `json:"storeMaxToken"`
	OK            bool   `json:"ok"`
}

func (d *leaseDriver) Reset(itf.Picks) error {
	*d = leaseDriver{variant: d.variant, coordinator: lease.NewVariant(d.variant)}
	return nil
}

func (d *leaseDriver) Step(action string, picks itf.Picks) error {
	const owner = "alice"
	const ttl = time.Hour // Non-expiry actions must not straddle a short TTL.
	switch action {
	case "acquire", "reacquire", "expire":
		duration := ttl
		if action == "expire" {
			duration = 15 * time.Millisecond
		}
		grant, ok := d.coordinator.Acquire(owner, duration)
		d.ok, d.token = ok, grant.Token
		if action != "reacquire" {
			d.firstToken = grant.Token
		}
		if action == "expire" && ok {
			// Wait against the SUT's actual monotonic deadline, not Quint logical time.
			for remaining := time.Until(grant.ExpiresAt); remaining > 0; remaining = time.Until(grant.ExpiresAt) {
				time.Sleep(remaining)
			}
		}
	case "renew", "expiredRenew":
		_, d.ok = d.coordinator.Renew(owner, d.token, ttl)
	case "wrongRenew":
		_, d.ok = d.coordinator.Renew(owner, d.token+1, ttl)
	case "release":
		d.ok = d.coordinator.Release(owner, d.token)
	case "staleRelease":
		d.ok = d.coordinator.Release(owner, d.firstToken)
	case "write":
		value, err := uintPick(picks, "value")
		if err != nil {
			return err
		}
		if value != 21 && value != 42 {
			return fmt.Errorf("unexpected lease value %d", value)
		}
		d.ok = d.coordinator.Write(d.token, int(value))
	case "staleWrite":
		d.ok = d.coordinator.Write(d.firstToken, 7)
	default:
		return fmt.Errorf("unknown lease action %q", action)
	}
	d.phase++
	return nil
}

func (d *leaseDriver) Snapshot() leaseState {
	s := d.coordinator.Snapshot()
	return leaseState{d.phase, s.HasActive, s.ActiveOwner, s.ActiveToken, s.NextToken,
		s.StoreHasValue, s.StoreValue, s.StoreMaxToken, d.ok}
}

func uintPick(picks itf.Picks, name string) (uint64, error) {
	n, ok := picks[name].(json.Number)
	if !ok {
		return 0, fmt.Errorf("missing integer pick %q", name)
	}
	return strconv.ParseUint(n.String(), 10, 64)
}
