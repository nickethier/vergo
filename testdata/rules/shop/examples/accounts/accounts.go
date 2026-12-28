package accounts

import (
	"cmp"
	"context"
	"errors"
	"fmt"
	"slices"
	"sort"
	"strings"
	"time"
)

// Errors as values.
var ErrNotFound = errors.New("not found")

type ValidationError struct{ Field string }

func (e *ValidationError) Error() string { return "invalid " + e.Field }

func Retryable(err error) bool { return err != nil && !errors.Is(err, ErrNotFound) }
func Find(ids []int, id int) error {
	for _, x := range ids {
		if x == id {
			return nil
		}
	}
	return fmt.Errorf("find %d: %w", id, ErrNotFound)
}
func Status(ids []int, id int) int {
	if err := Find(ids, id); errors.Is(err, ErrNotFound) {
		return 404
	} else if err != nil {
		return 500
	}
	return 200
}
func Validate(name string) error {
	if name == "" {
		return &ValidationError{Field: "name"}
	}
	return nil
}

// Time.
func Backoff(attempt int, base, max time.Duration) time.Duration {
	d := base
	for i := 0; i < attempt && d < max; i++ {
		d *= 2
	}
	return min(d, max)
}
func Expired(now, issued time.Time, ttl time.Duration) bool { return now.Sub(issued) > ttl }
func Before(a, b time.Time) bool                            { return a.Before(b) }

// Generics.
func Map[T, U any](xs []T, f func(T) U) []U {
	out := make([]U, 0, len(xs))
	for _, x := range xs {
		out = append(out, f(x))
	}
	return out
}
func Names(us []User) []string { return Map(us, func(u User) string { return u.Name }) }
func Max[T cmp.Ordered](a, b T) T {
	if a > b {
		return a
	}
	return b
}
func MaxInt(a, b int) int { return Max(a, b) }

type Set[T comparable] struct{ m map[T]struct{} }

func (s Set[T]) Has(v T) bool              { _, ok := s.m[v]; return ok }
func HasName(s Set[string], n string) bool { return s.Has(n) }

// Sorting and searching.
type User struct {
	Name string
	Age  int
}

func SortInts(xs []int) []int { ys := slices.Clone(xs); slices.Sort(ys); return ys }
func SortUsers(us []User) []User {
	ys := slices.Clone(us)
	sort.Slice(ys, func(i, j int) bool { return ys[i].Age < ys[j].Age })
	return ys
}
func HasRole(roles []string, r string) bool { return slices.Contains(roles, r) }

// Maps built in the function.
func Count(xs []string) map[string]int {
	m := map[string]int{}
	for _, x := range xs {
		m[x]++
	}
	return m
}
func Dedup(xs []string) []string {
	seen := map[string]bool{}
	var out []string
	for _, x := range xs {
		if !seen[x] {
			seen[x] = true
			out = append(out, x)
		}
	}
	return out
}

// Text.
func Slug(s string) string    { return strings.ReplaceAll(strings.ToLower(s), " ", "-") }
func Lower(s string) string   { return strings.ToLower(s) }
func Join(xs []string) string { return strings.Join(xs, ",") }
func Words(s string) int      { return len(strings.Fields(s)) }
func Build(xs []string) string {
	var b strings.Builder
	for _, x := range xs {
		b.WriteString(x)
		b.WriteByte(';')
	}
	return b.String()
}
func Runes(s string) int { return len([]rune(s)) }

// Structs, slices of pointers, recursion, state.
type Account struct{ Balance int }

func (a *Account) Add(n int) { a.Balance += n }

type Bank struct{ accounts []Account }

func (b *Bank) Deposit(i, n int) { b.accounts[i].Add(n) }
func (b *Bank) Transfer(from, to, n int) error {
	if n <= 0 || b.accounts[from].Balance < n {
		return errors.New("refused")
	}
	b.accounts[from].Balance -= n
	b.accounts[to].Balance += n
	return nil
}
func SumPtrs(as []*Account) int {
	t := 0
	for _, a := range as {
		t += a.Balance
	}
	return t
}

type Tree struct {
	Left, Right *Tree
	V           int
}

func (t *Tree) Size() int {
	if t == nil {
		return 0
	}
	return 1 + t.Left.Size() + t.Right.Size()
}
func Fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}

// Context and dependencies.
func WithCtx(ctx context.Context, n int) int { return n + 1 }

type Store interface{ Get(id int) (int, error) }

func Fetch(s Store, id int) (int, error) {
	v, err := s.Get(id)
	if err != nil {
		return 0, err
	}
	return v * 2, nil
}

type Limiter struct {
	tokens int
	now    func() time.Time
}

func (l *Limiter) Allow() bool {
	if l.tokens == 0 {
		return false
	}
	l.tokens--
	return true
}
func Clean(s string) (out string, err error) {
	defer func() {
		if out == "" {
			err = errors.New("empty")
		}
	}()
	return strings.TrimSpace(s), nil
}
