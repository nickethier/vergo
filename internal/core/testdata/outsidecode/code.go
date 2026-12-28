// Package outsidecode hands lists, maps, pointers and functions to code that
// Vergo does not know.
package outsidecode

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"fmt"
	"io"
	"iter"
	"strings"
	"time"
)

type Line struct{ Item, Count int }

type Order struct {
	ID       string
	Discount int
	Lines    []Line
	At       time.Time
}

type Store interface {
	Has(key string) bool
	Save(xs []int) error
	Put(o Order) error
	Lines(id string, ls []Line) (int, error)
	Change(o *Order) error
	Counts(m map[string]int) error
	Each(f func(key string, n int) bool) error
	Within(f func(s Store) error) error
	Ask(ctx context.Context, n int) (int, error)
	All() iter.Seq[int]
	Any(v any) error
	Events() chan int
	Nested(f func(g func(int)) error) error
}

type Logger interface{ Print(msg string, args ...any) }

// A Service has a pointer that can be nil in front of its methods.
type Service struct {
	store Store
	log   Logger
	limit int
}

var errStop = errors.New("stop")

func Batches(s Store, xs []int, size int) (sent int, err error) {
	var batch []int
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) >= size {
			if err := s.Save(batch); err != nil {
				return sent, err
			}
			sent += len(batch)
			batch = nil
		}
	}
	return sent, nil
}

// BatchesReused goes on with the same memory.
func BatchesReused(s Store, xs []int) (n int) {
	batch := make([]int, 0, 4)
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) == 2 {
			_ = s.Save(batch)
			n += batch[0]
			batch = batch[:0]
		}
	}
	return n
}

// BatchesKept goes on after a call that failed, so the list is not a new one.
func BatchesKept(s Store, xs []int) (n int) {
	var batch []int
	for _, x := range xs {
		batch = append(batch, x)
		if len(batch) >= 2 {
			if s.Save(batch) != nil {
				continue
			}
			batch = nil
		}
	}
	return n + len(batch) + at(batch)
}

func at(xs []int) int {
	if len(xs) == 0 {
		return 0
	}
	return xs[0]
}

// Stored stops after an error, so nothing reads what the first call got.
func Stored(s Store, id string, ls []Line, n int, clock func() time.Time) (int, error) {
	o := Order{ID: id, Lines: ls, At: clock()}
	if n > 5 {
		o.Discount = n
	}
	if err := s.Put(o); err != nil {
		return 0, err
	}
	return o.Discount, nil
}

func Discounts(s Store, os []Order) (n int) {
	for _, o := range os {
		if o.Discount > 0 && s.Has(o.ID) {
			n++
		}
	}
	return n
}

func SavedThenRead(s Store, xs []int) int {
	_ = s.Save(xs)
	return at(xs)
}

func SavedAlias(s Store, ls []Line) int {
	_, _ = s.Lines("a", ls)
	o := Order{Lines: ls}
	if len(o.Lines) == 0 {
		return 0
	}
	return o.Lines[0].Count
}

// Older reads an order that existed before the one that it hands over.
func Older(s Store, o *Order) (string, error) {
	next := &Order{ID: o.ID + "2", Discount: o.Discount}
	if err := s.Change(next); err != nil {
		return "", err
	}
	return o.ID, nil
}

func ChangedThenRead(s Store, id string) string {
	o := &Order{ID: id}
	_ = s.Change(o)
	return o.ID
}

func Counted(s Store, words []string) (int, error) {
	counts := map[string]int{}
	for _, w := range words {
		counts[w]++
	}
	n := len(counts)
	return n, s.Counts(counts)
}

func CountedThenRead(s Store, words []string) int {
	counts := map[string]int{"a": len(words)}
	_ = s.Counts(counts)
	return counts["a"]
}

// Summary is a struct that a function literal changes.
type Summary struct {
	Keys, Total int
	Last        string
	Full        bool
}

func (s *Service) Summarize() (Summary, error) {
	sum := Summary{Last: "none"}
	err := s.store.Each(func(key string, n int) bool {
		if sum.Keys >= 100 {
			sum.Full = true
			return false
		}
		sum.Keys++
		sum.Total += n
		sum.Last = key
		return true
	})
	if err != nil {
		s.log.Print("summary", "err", err != nil, "keys", sum.Keys)
		return Summary{}, err
	}
	return sum, nil
}

// SummaryAddress keeps the address of the struct.
func SummaryAddress(s Store) int {
	sum := Summary{}
	p := &sum
	_ = s.Each(func(string, int) bool { sum.Keys++; return true })
	return p.Keys
}

func (s *Service) Known(name string) bool {
	name = strings.ToUpper(strings.TrimSpace(name))
	return name != "" && s.store.Has(name)
}

func Update(s Store) (n int, err error) {
	err = s.Within(func(tx Store) error {
		if tx == nil || !tx.Has("a") {
			return errStop
		}
		n++
		return nil
	})
	return n, err
}

func Positive(s Store) (n int) {
	for x := range s.All() {
		if x < 0 {
			break
		}
		n++
	}
	return n
}

func Nested(s Store) (n int) {
	_ = s.Nested(func(g func(int)) error { g(1); n++; return nil })
	return n
}

func Wait(ctx context.Context, s Store, tries int) (int, error) {
	ctx, cancel := context.WithTimeout(ctx, time.Second)
	defer cancel()
	for i := range max(min(tries, 5), 0) {
		n, err := s.Ask(ctx, i)
		if err == nil {
			return n, nil
		}
		select {
		case <-ctx.Done():
			return i, ctx.Err()
		case <-time.After(time.Millisecond):
		}
	}
	return tries, errStop
}

func WaitEvent(ctx context.Context, s Store) int {
	select {
	case <-ctx.Done():
		return 0
	case n := <-s.Events():
		return n
	}
}

func Logged(s Store, o *Order) int {
	_ = s.Any(o)
	return o.Discount
}

type Closer interface{ Close() error }

func Closed(s Store) bool {
	c, ok := s.(Closer)
	return ok && c.Close() == nil
}

type memory struct{ Store }

func (memory) Close() error { return errStop }

func Key(prefix string, parts []string, page int) string {
	h := sha256.New()
	fmt.Fprintf(h, "%s/%d", prefix, page)
	for _, p := range parts {
		io.WriteString(h, p)
	}
	return prefix + ":" + hex.EncodeToString(h.Sum(nil))
}
