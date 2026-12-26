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

// Address is where the shop gets mail for a user.
func (m *Mailer) Address(user string) string { return user + "@" + m.host }

// LabelFile is the file that the label printer reads.
func LabelFile(order string) string { return "labels/" + order + ".zpl" }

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

func each[T any](items []T, f func(T)) {
	for _, item := range items {
		f(item)
	}
}

// HighestOffer returns the highest offer, or 0.
func HighestOffer(offers []int) int {
	best := 0
	each(offers, func(offer int) {
		if offer > best {
			best = offer
		}
	})
	return best
}

// CountAbove counts the prices above a limit.
func CountAbove(prices []int, limit int) int {
	n := 0
	each(prices, func(price int) {
		if price > limit {
			n++
		}
	})
	return n
}

// FillVan adds parcels up to 1000 kg and counts the ones that stay behind.
func FillVan(first, second, third int) (load, left int) {
	kg, behind := 0, 0
	add := func(parcel int) {
		if parcel < 0 || kg > 1000-parcel {
			behind++
			return
		}
		kg += parcel
	}
	add(first)
	add(second)
	add(third)
	return kg, behind
}

// Tickets returns the next two ticket numbers.
func Tickets(last uint16) (uint16, uint16) {
	next := func() uint16 { last++; return last }
	a := next()
	b := next()
	return a, b
}
