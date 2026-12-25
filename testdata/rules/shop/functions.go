package shop

import (
	"errors"
	"slices"
)

// Mailer sends the shop's mail.
type Mailer struct {
	host    string
	retries int
	secure  bool
}

// MailOption changes one setting of a new Mailer.
type MailOption func(*Mailer)

func WithHost(host string) MailOption { return func(m *Mailer) { m.host = host } }

// WithRetries never goes above 10.
func WithRetries(n int) MailOption {
	if n > 10 {
		n = 10
	}
	return func(m *Mailer) { m.retries = n }
}

func Insecure() MailOption { return func(m *Mailer) { m.secure = false } }

// NewMailer is secure unless an option says otherwise.
func NewMailer(options ...MailOption) *Mailer {
	m := &Mailer{host: "localhost", retries: 3, secure: true}
	for _, option := range options {
		option(m)
	}
	return m
}

func (m *Mailer) Host() string { return m.host }

// Tape is a stream of bytes from a till.
type Tape struct {
	data []byte
	pos  int
}

func (t *Tape) Next() (byte, error) {
	if t.pos >= len(t.data) {
		return 0, errors.New("end of tape")
	}
	b := t.data[t.pos]
	t.pos++
	return b, nil
}

// ReadPair reads a number of two bytes, the high one first.
func ReadPair(next func() (byte, error)) (uint16, error) {
	high, err := next()
	if err != nil {
		return 0, err
	}
	low, err := next()
	if err != nil {
		return 0, err
	}
	return uint16(high)<<8 | uint16(low), nil
}

// NameCheck is one demand on the name of a product.
type NameCheck func(string) error

func NotBlank(name string) error {
	if name == "" {
		return errors.New("a product needs a name")
	}
	return nil
}

func ShorterThan(n int) NameCheck {
	return func(name string) error {
		if len(name) >= n {
			return errors.New("the name is too long")
		}
		return nil
	}
}

func checkAll(name string, checks ...NameCheck) error {
	for _, check := range checks {
		if err := check(name); err != nil {
			return err
		}
	}
	return nil
}

func CheckProductName(name string) error { return checkAll(name, NotBlank, ShorterThan(40)) }

// keep returns the elements that ok accepts.
func keep[T any](items []T, ok func(T) bool) []T {
	var kept []T
	for _, item := range items {
		if ok(item) {
			kept = append(kept, item)
		}
	}
	return kept
}

func PricesUpTo(prices []int, limit int) []int {
	return keep(prices, func(price int) bool { return price <= limit })
}

func HasPriceAbove(prices []int, limit int) bool {
	return slices.ContainsFunc(prices, func(price int) bool { return price > limit })
}
