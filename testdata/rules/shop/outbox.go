package shop

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"time"
)

var (
	errOutboxSize   = errors.New("size must be above zero")
	errOutboxGone   = errors.New("closed")
	errOutboxEmpty  = errors.New("nothing to ship")
	errOutboxGaveUp = errors.New("gave up")
)

type Pallet struct {
	ID       string
	Customer string
	Weight   int
	Cents    int
	Attempts int
	Fragile  bool
	Items    []PalletItem
	Packed   time.Time
}

type PalletItem struct {
	SKU   string
	Count int
}

// OutboxTx is one transaction of an OutboxStore.
type OutboxTx interface {
	Insert(p Pallet) error
	InsertItems(id string, items []PalletItem) (int, error)
}

// OutboxStore keeps pallets. It is code from outside that calls functions of
// the shop.
type OutboxStore interface {
	Within(ctx context.Context, f func(tx OutboxTx) error) error
	Each(ctx context.Context, customer string, f func(p Pallet) bool) error
	Update(ctx context.Context, p Pallet) error
}

type OutboxQueue interface {
	Publish(ctx context.Context, topic string, body []byte) error
}

type OutboxConfig struct {
	Topic   string
	Retries int
	Backoff time.Duration
}

// Outbox sends the pallets of the shop.
type Outbox struct {
	store OutboxStore
	queue OutboxQueue
	cfg   OutboxConfig
	clock func() time.Time
	log   func(msg string, args ...any)
}

// Ship stores a pallet with its items in one transaction and announces it.
func (o *Outbox) Ship(ctx context.Context, customer string, items []PalletItem, cents int) (Pallet, error) {
	if err := ctx.Err(); err != nil {
		return Pallet{}, fmt.Errorf("ship: %w", err)
	}
	if len(items) == 0 {
		return Pallet{}, errOutboxEmpty
	}
	p := Pallet{ID: customer + "-1", Customer: customer, Cents: cents, Items: items, Packed: o.clock()}
	if cents > 10000 {
		p.Fragile = true
	}
	stored := 0
	err := o.store.Within(ctx, func(tx OutboxTx) error {
		if tx == nil {
			return errOutboxGone
		}
		if err := tx.Insert(p); err != nil {
			return fmt.Errorf("insert %s: %w", p.ID, err)
		}
		n, err := tx.InsertItems(p.ID, p.Items)
		if err != nil {
			return err
		}
		stored = n
		return nil
	})
	if err != nil {
		return Pallet{}, err
	}
	if err := o.queue.Publish(ctx, o.cfg.Topic, []byte(p.ID)); err != nil {
		o.log("publish failed", "pallet", p.ID)
	}
	return Pallet{ID: p.ID, Customer: customer, Cents: cents, Fragile: p.Fragile, Attempts: max(stored, 0)}, nil
}

type OutboxSummary struct {
	Pallets, Fragile, Sturdy int
	Heaviest                 int
	Last                     string
	Cut                      bool
}

// Summarize walks over the pallets of a customer.
func (o *Outbox) Summarize(ctx context.Context, customer string, limit int) (OutboxSummary, error) {
	var sum OutboxSummary
	if limit <= 0 {
		return sum, errOutboxSize
	}
	err := o.store.Each(ctx, customer, func(p Pallet) bool {
		if sum.Pallets >= limit {
			sum.Cut = true
			return false
		}
		sum.Pallets++
		if p.Fragile {
			sum.Fragile++
		} else {
			sum.Sturdy++
		}
		sum.Heaviest = max(sum.Heaviest, p.Weight)
		sum.Last = p.ID
		return true
	})
	if err != nil {
		return OutboxSummary{}, fmt.Errorf("summarize %q: %w", customer, err)
	}
	return sum, nil
}

// Retry calls the store until it accepts a pallet, the context ends or the
// attempts are used up.
func (o *Outbox) Retry(ctx context.Context, p Pallet) (int, error) {
	ctx, cancel := context.WithTimeout(ctx, 30*time.Second)
	defer cancel()
	wait := o.cfg.Backoff
	attempts := 0
	for attempts < max(1, min(o.cfg.Retries, 8)) {
		attempts++
		err := o.store.Update(ctx, Pallet{ID: p.ID, Cents: p.Cents, Attempts: attempts})
		if err == nil {
			return attempts, nil
		}
		if errors.Is(err, errOutboxGone) {
			return attempts, err
		}
		select {
		case <-ctx.Done():
			return attempts, ctx.Err()
		case <-time.After(wait):
		}
		if wait < time.Second {
			wait *= 2
		}
	}
	return attempts, errOutboxGaveUp
}

// Announce publishes the names of pallets in batches.
func (o *Outbox) Announce(ctx context.Context, ids []string, size int) (sent int, err error) {
	if size <= 0 {
		return 0, errOutboxSize
	}
	var body []byte
	pending := 0
	flush := func() error {
		if pending == 0 {
			return nil
		}
		if err := o.queue.Publish(ctx, o.cfg.Topic, body); err != nil {
			return fmt.Errorf("after %d pallets: %w", sent, err)
		}
		sent += pending
		body, pending = nil, 0
		return nil
	}
	for _, id := range ids {
		if ctx.Err() != nil {
			return sent, ctx.Err()
		}
		body = append(append(body, id...), '\n')
		pending++
		if pending >= size {
			if err := flush(); err != nil {
				return sent, err
			}
		}
	}
	err = flush()
	return sent, err
}

// PalletKey names the content of a pallet, whatever its state is.
func PalletKey(p Pallet) string {
	h := sha256.New()
	io.WriteString(h, p.Customer)
	h.Write([]byte{0})
	fmt.Fprintf(h, "%d", p.Cents)
	for _, item := range p.Items {
		fmt.Fprintf(h, "|%s*%d", item.SKU, item.Count)
	}
	return "pallet:" + hex.EncodeToString(h.Sum(nil))
}
