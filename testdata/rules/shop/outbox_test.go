package shop

import (
	"context"
	"errors"
	"time"
)

func RuleShipNeedsItems(o *Outbox, ctx context.Context, customer string, cents int) bool {
	if o == nil {
		return true
	}
	_, err := o.Ship(ctx, customer, nil, cents)
	return err != nil
}

func RuleShipKeepsPrice(o *Outbox, customer string, items []PalletItem, cents int) bool {
	if o == nil {
		return true
	}
	p, err := o.Ship(context.Background(), customer, items, cents)
	return err != nil || p.Cents == cents && p.Attempts >= 0
}

// The store can return without calling the function, so nothing is stored.
func RuleShipStoresItems(o *Outbox, ctx context.Context, items []PalletItem) bool {
	if o == nil {
		return true
	}
	p, err := o.Ship(ctx, "a", items, 5)
	return err != nil || p.Attempts > 0
}

func RuleSummaryWithinLimit(o *Outbox, ctx context.Context, customer string, limit int) bool {
	if o == nil {
		return true
	}
	sum, err := o.Summarize(ctx, customer, limit)
	return err != nil || sum.Pallets <= limit
}

func RuleSummaryAddsUp(o *Outbox, ctx context.Context, customer string, limit int) bool {
	if o == nil {
		return true
	}
	sum, err := o.Summarize(ctx, customer, limit)
	return err != nil || sum.Fragile+sum.Sturdy == sum.Pallets
}

func RuleSummaryErrorIsEmpty(o *Outbox, ctx context.Context, customer string, limit int) bool {
	if o == nil {
		return true
	}
	sum, err := o.Summarize(ctx, customer, limit)
	return err == nil || sum.Pallets == 0
}

func RuleOutboxRetries(o *Outbox, ctx context.Context, p Pallet) bool {
	if o == nil {
		return true
	}
	n, _ := o.Retry(ctx, p)
	return n >= 1 && n <= 8
}

func RuleOutboxGivesUpLate(o *Outbox, ctx context.Context, p Pallet) bool {
	if o == nil || o.cfg.Retries < 3 {
		return true
	}
	n, err := o.Retry(ctx, p)
	return !errors.Is(err, errOutboxGaveUp) || n >= 3
}

func RuleAnnounceNeedsSize(o *Outbox, ctx context.Context, ids []string, size int) bool {
	if o == nil {
		return true
	}
	sent, err := o.Announce(ctx, ids, size)
	return size > 0 || sent == 0 && err != nil
}

func RuleAnnounceEach(o *Outbox, ctx context.Context, ids []string, size int) bool {
	if o == nil {
		return true
	}
	sent, err := o.Announce(ctx, ids, size)
	return err != nil || sent == len(ids)
}

func RulePalletKeyIgnoresState(p Pallet, attempts int, at time.Time) bool {
	q := p
	q.Attempts, q.Packed = attempts, at
	return PalletKey(p) == PalletKey(q)
}

func RulePalletKeyLength(p Pallet) bool { return len(PalletKey(p)) == 71 }
