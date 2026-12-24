// Package shop is a small service whose rules measure what vergo verify can
// prove. It is written the way people write such code, not to suit Vergo, and
// Page has a real overflow bug. Change it only to add a rule.
package shop

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
	"time"
)

type Status string

const (
	Pending   Status = "pending"
	Paid      Status = "paid"
	Shipped   Status = "shipped"
	Cancelled Status = "cancelled"
)

func CanTransition(from, to Status) bool {
	switch from {
	case Pending:
		return to == Paid || to == Cancelled
	case Paid:
		return to == Shipped || to == Cancelled
	}
	return false
}

type State int

const (
	Open State = iota
	Closed
	Archived
)

func (s State) CanEdit() bool { return s == Open }

type User struct {
	ID    string
	Admin bool
	OrgID string
}
type Doc struct {
	Owner  string
	OrgID  string
	Public bool
}

func CanView(u User, d Doc) bool {
	return d.Public || (u.OrgID == d.OrgID && (u.Admin || u.ID == d.Owner))
}

func Discount(cents, percent int64) int64 {
	if percent < 0 {
		percent = 0
	}
	if percent > 100 {
		percent = 100
	}
	return cents - cents*percent/100
}

var ErrInsufficient = errors.New("insufficient funds")

type Account struct{ Balance int64 }

func NewAccount(opening int64) *Account {
	if opening < 0 {
		opening = 0
	}
	return &Account{Balance: opening}
}

func OpenAccount(opening int64) (*Account, error) {
	if opening < 0 {
		return nil, fmt.Errorf("bad opening balance %d", opening)
	}
	return &Account{Balance: opening}, nil
}

func (a *Account) Withdraw(n int64) error {
	if n <= 0 {
		return fmt.Errorf("bad amount %d", n)
	}
	if n > a.Balance {
		return ErrInsufficient
	}
	a.Balance -= n
	return nil
}

func (a *Account) Take(n int64) bool {
	if n <= 0 || n > a.Balance {
		return false
	}
	a.Balance -= n
	return true
}

type Item struct {
	Cents int64
	Qty   int64
}

func Total(items []Item) int64 {
	var t int64
	for _, i := range items {
		t += i.Cents * i.Qty
	}
	return t
}

func Sum(xs []uint64) uint64 {
	var t uint64
	for _, x := range xs {
		t += x
	}
	return t
}

// InStock is true if there are items and none has run out.
func InStock(quantities []int) bool {
	for _, q := range quantities {
		if q <= 0 {
			return false
		}
	}
	return len(quantities) > 0
}

// SameLines is true if two orders list the same products in the same order.
func SameLines(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

func DisplayName(name string) string {
	name = strings.TrimSpace(name)
	if name == "" {
		return "guest"
	}
	return name
}

// A QuantityError reports a quantity that the shop does not sell.
type QuantityError struct{ Quantity, Max int }

func (e *QuantityError) Error() string {
	return fmt.Sprintf("quantity %d is not between 1 and %d", e.Quantity, e.Max)
}

func CheckQuantity(n int) error {
	if n < 1 || n > 99 {
		return &QuantityError{Quantity: n, Max: 99}
	}
	return nil
}

func ParseQuantity(text string) (int, error) {
	n, err := strconv.Atoi(text)
	if err != nil {
		return 0, err
	}
	return n, CheckQuantity(n)
}

func Contains(xs []string, s string) bool {
	for _, x := range xs {
		if x == s {
			return true
		}
	}
	return false
}

func Backoff(attempt int) time.Duration {
	d := 100 * time.Millisecond
	for i := 0; i < attempt; i++ {
		d *= 2
		if d > 30*time.Second {
			return 30 * time.Second
		}
	}
	return d
}

func Page(total, size, page int) (start, end int) {
	if size <= 0 || page < 0 {
		return 0, 0
	}
	start = page * size
	if start > total {
		start = total
	}
	end = start + size
	if end > total {
		end = total
	}
	return
}

func Expired(now, exp time.Time) bool { return !now.Before(exp) }

func ValidatePort(p int) error {
	if p < 1 || p > 65535 {
		return errors.New("port out of range")
	}
	return nil
}
func ParsePort(p int) (uint16, error) {
	if err := ValidatePort(p); err != nil {
		return 0, fmt.Errorf("parse: %w", err)
	}
	return uint16(p), nil
}

type Limiter struct {
	Max, Used int
	names     map[string]int
}

func NewLimiter(max int) *Limiter {
	return &Limiter{Max: max, names: map[string]int{}}
}

func (l *Limiter) Allow(n int) bool {
	if n < 0 || n > l.Max-l.Used {
		return false
	}
	l.Used += n
	return true
}
func (l *Limiter) Remaining() int { return l.Max - l.Used }

// Dedupe drops the repeats from a sorted slice.
func Dedupe(xs []int) []int {
	var out []int
	for i, x := range xs {
		if i == 0 || xs[i-1] != x {
			out = append(out, x)
		}
	}
	return out
}

func Evens(xs []int) []int {
	out := make([]int, 0, len(xs))
	for _, x := range xs {
		if x%2 == 0 {
			out = append(out, x)
		}
	}
	return out
}

type Cart struct{ Items []string }

func (c *Cart) Add(s string) { c.Items = append(c.Items, s) }
func (c *Cart) Count() int   { return len(c.Items) }

type Roles []string

func (r Roles) Has(x string) bool {
	for _, v := range r {
		if v == x {
			return true
		}
	}
	return false
}

var limits = map[string]int{"free": 10, "pro": 100}

func Limit(plan string) int { return limits[plan] }

var maxRetries = 5

func CanRetry(n int) bool { return n < maxRetries }

// LinkScheme is what comes before "://" in a link, or "https" without one.
func LinkScheme(link string) string {
	if scheme, _, ok := strings.Cut(link, "://"); ok {
		return scheme
	}
	return "https"
}
