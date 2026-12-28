package outsidecode

import (
	"context"
	"time"
)

func RuleBatches(s Store, xs []int, size int) bool {
	n, _ := Batches(s, xs, size)
	return n >= 0
}

// Refused: read of something that code from outside may have changed
func RuleBatchesReused(s Store, xs []int) bool { return BatchesReused(s, xs) >= 0 }

// Refused: read of something that code from outside may have changed
func RuleBatchesKept(s Store, xs []int) bool { return BatchesKept(s, xs) >= 0 }

func RuleStored(s Store, id string, ls []Line, n int, clock func() time.Time) bool {
	d, err := Stored(s, id, ls, n, clock)
	return err == nil || d == 0
}

func RuleStoredOrder(s Store, o Order, clock func() time.Time) bool {
	_, err := Stored(s, o.ID, o.Lines, o.Discount, clock)
	return err == nil || !o.At.IsZero() || o.Discount == o.Discount
}

func RuleLines(s Store, os []Order) bool {
	for _, o := range os {
		if len(o.Lines) > 9 {
			return true
		}
	}
	return s.Has("a") || true
}

// Refused: read of something that code from outside may have changed
func RuleSavedThenRead(s Store, xs []int) bool { return SavedThenRead(s, xs) == 0 }

// Refused: read of something that code from outside may have changed
func RuleSavedAlias(s Store, ls []Line) bool { return SavedAlias(s, ls) == 0 }

func RuleOlder(s Store, o *Order) bool {
	if o == nil {
		return true
	}
	id, err := Older(s, o)
	return err != nil || id == o.ID
}

// Refused: read of something that code from outside may have changed
func RuleChangedThenRead(s Store, id string) bool { return ChangedThenRead(s, id) == id }

func RuleCounted(s Store, words []string) bool {
	n, _ := Counted(s, words)
	return n <= len(words)
}

// Refused: read of something that code from outside may have changed
func RuleCountedThenRead(s Store, words []string) bool { return CountedThenRead(s, words) >= 0 }

func RuleSummarize(s *Service) bool {
	sum, err := s.Summarize()
	return err != nil || sum.Keys <= 100
}

func RuleSummaryAddress(s Store) bool { return SummaryAddress(s) >= 0 }

func RuleKnown(s *Service, name string) bool { return s == nil || !s.Known(" ") }

func RuleUpdate(s Store) bool {
	n, _ := Update(s)
	return n >= 0
}

func RulePositive(s Store) bool { return Positive(s) >= 0 }

// Refused: unsupported use of a pointer
func RuleNested(s Store) bool { return Nested(s) >= 0 }

func RuleWait(ctx context.Context, s Store, tries int) bool {
	n, err := Wait(ctx, s, tries)
	return err == nil || n <= max(tries, 5)
}

// Refused: gets a channel from code from outside
func RuleWaitEvent(ctx context.Context, s Store) bool { return WaitEvent(ctx, s) == 0 }

// Refused: hands a value of type interface{} to code from outside
func RuleLogged(s Store, o *Order) bool { return o == nil || Logged(s, o) == 0 }

func RuleClosed(s Store) bool { return Closed(s) || s.Has("a") || true }

// Refused: type assertion to an interface
func RuleClosedMemory(s Store) bool { return !Closed(memory{s}) }

func RuleKey(prefix string, parts []string, page int) bool {
	return Key(prefix, parts, page) == Key(prefix, parts, page)
}
