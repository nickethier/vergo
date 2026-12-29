package main

import (
	"strings"
	"testing"
)

// These functions hand functions, lists and contexts to code from outside.
const callbackSource = `package pay

import (
	"context"
	"crypto/sha256"
	"encoding/hex"
	"errors"
	"iter"
	"time"
)

type Tx interface{ Put(id int) error }

type Ledger interface {
	Each(f func(name string, cents int) bool)
	Within(f func(tx Tx) error) error
	Names() iter.Seq2[string, int]
	Save(cents []int) error
	Ask(ctx context.Context, id int) (int, error)
}

var errStop = errors.New("stop")

func Dearest(l Ledger) int {
	most := 0
	l.Each(func(_ string, cents int) bool { most = max(most, cents); return true })
	return most
}

func Keep(l Ledger, limit int) (kept []int) {
	l.Each(func(_ string, cents int) bool {
		if cents <= limit {
			kept = append(kept, cents)
		}
		return true
	})
	return kept
}

func Seen(l Ledger) (n int, full bool) {
	l.Each(func(string, int) bool {
		if n >= 3 {
			full = true
			return false
		}
		n++
		return true
	})
	return n, full
}

func Move(l Ledger, id int) (moved int, err error) {
	err = l.Within(func(tx Tx) error {
		if tx == nil || id < 0 {
			return errStop
		}
		if err := tx.Put(id); err != nil {
			return err
		}
		moved = 1
		return nil
	})
	if err != nil {
		return 0, err
	}
	return moved, nil
}

func First(l Ledger) string {
	for name := range l.Names() {
		if name != "" {
			return name
		}
	}
	return "none"
}

func Send(l Ledger, cents []int, size int) (sent int, err error) {
	var batch []int
	for _, c := range cents {
		batch = append(batch, c)
		if len(batch) < size {
			continue
		}
		if err := l.Save(batch); err != nil {
			return sent, err
		}
		sent++
		batch = nil
	}
	return sent, nil
}

func Ask(ctx context.Context, l Ledger, id int) (int, error) {
	if err := ctx.Err(); err != nil {
		return 0, err
	}
	n, err := l.Ask(ctx, id)
	if err != nil {
		return 0, err
	}
	return max(n, 0), nil
}

func Wait(ctx context.Context, d time.Duration) (bool, error) {
	select {
	case <-ctx.Done():
		return false, ctx.Err()
	case <-time.After(d):
		return true, nil
	}
}

// Close uses a method that only some ledgers have.
func Close(l Ledger) int {
	if c, ok := l.(interface{ Close() error }); ok {
		_ = c.Close()
		return 1
	}
	return 0
}

func Key(tenant, name string) string {
	h := sha256.New()
	h.Write([]byte(tenant))
	h.Write([]byte{0})
	h.Write([]byte(name))
	return hex.EncodeToString(h.Sum(nil))
}
`

const callbackTests = `package pay

import (
	"context"
	"time"
)

func RuleDearest(l Ledger) bool             { return Dearest(l) >= 0 }
func RuleKeep(l Ledger, limit, i int) bool  { ks := Keep(l, limit); return i < 0 || i >= len(ks) || ks[i] <= limit }
func RuleSeen(l Ledger) bool                { n, full := Seen(l); return n <= 3 && (!full || n == 3) }
func RuleMove(l Ledger, id int) bool        { n, err := Move(l, id); return err == nil || n == 0 }
func RuleFirst(l Ledger) bool               { return First(l) != "" }
func RuleSend(l Ledger, xs []int, k int) bool { n, _ := Send(l, xs, k); return n >= 0 }
func RuleAsk(ctx context.Context, l Ledger, id int) bool { n, _ := Ask(ctx, l, id); return n >= 0 }
func RuleWait(ctx context.Context, d time.Duration) bool { ok, err := Wait(ctx, d); return ok == (err == nil) }
func RuleOpen(n int) bool                   { return context.Background().Err() == nil }
func RuleOther(l Ledger) bool               { n := Close(l); return n == 0 || n == 1 }

// The function can run never, once or often, and get anything.
func RuleFalseRuns(l Ledger) bool           { n, _ := Seen(l); return n > 0 }
func RuleFalseStops(l Ledger) bool          { _, full := Seen(l); return !full }
func RuleFalseNoCall(l Ledger) bool         { n, _ := Seen(l); return n == 0 }
func RuleFalseSmall(l Ledger) bool          { return Dearest(l) < 1000 }
func RuleFalseEmpty(l Ledger) bool          { return len(Keep(l, 5)) == 0 }
func RuleFalseSame(l Ledger) bool           { return Dearest(l) == Dearest(l) }
func RuleFalseName(l Ledger) bool           { return First(l) == "none" }

// The code outside may ignore the error of the function that it calls.
func RuleFalsePassesOn(l Ledger, id int) bool { _, err := Move(l, id); return id >= 0 || err != nil }
func RuleFalseMoved(l Ledger, id int) bool  { n, err := Move(l, id); return err != nil || n == 1 }

// A context can be done, and can become done.
func RuleFalseAlive(ctx context.Context) bool { return ctx.Err() == nil }
func RuleFalseDone(ctx context.Context, d time.Duration) bool { ok, _ := Wait(ctx, d); return !ok }
func RuleFalseStays(ctx context.Context, l Ledger) bool { a := ctx.Err(); _, _ = l.Ask(ctx, 1); return a != nil || ctx.Err() == nil }
func RuleFalseTimeout(l Ledger) bool {
	ctx, cancel := context.WithTimeout(context.Background(), time.Hour)
	defer cancel()
	return ctx.Err() == nil
}

// Any ledger can have another method.
func RuleFalseNoOther(l Ledger) bool        { return Close(l) == 0 }
func RuleFalseOther(l Ledger) bool          { return Close(l) == 1 }
`

const checksumTests = `package pay

import "crypto/sha256"

func RuleKeySame(a, b string) bool          { return Key(a, b) == Key(a, b) }

// Two texts can have one checksum, as far as Vergo knows.
func RuleFalseCollide(a, b string) bool     { return a == b || sha256.Sum256([]byte(a)) != sha256.Sum256([]byte(b)) }
func RuleFalseByte(a string) bool           { s := sha256.Sum256([]byte(a)); return s[0] != 7 }
func RuleFalseKey(a, b string) bool         { return Key(a, b) == Key(b, a) }
`

func TestCallbackRules(t *testing.T) {
	proveRules(t, callbackSource, callbackTests, strings.Count(callbackTests, "\nfunc Rule"))
}

// The rules about checksums have a test of their own, because Vergo looks for a
// proof of RuleFalseKey for minutes.
func TestChecksumRules(t *testing.T) {
	proveRules(t, callbackSource, checksumTests, strings.Count(checksumTests, "\nfunc Rule"))
}
