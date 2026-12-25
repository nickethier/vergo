package shop

import (
	"errors"
	"io"
	"strings"
)

// PaymentMethod is one way to pay. Only types of this package implement it, as
// in the code that protobuf generates for a oneof.
type PaymentMethod interface{ isPaymentMethod() }

type CardPayment struct {
	Number     string
	LimitCents int64
}
type GiftCard struct{ BalanceCents int64 }
type CashPayment struct{}

func (*CardPayment) isPaymentMethod() {}
func (*GiftCard) isPaymentMethod()    {}
func (CashPayment) isPaymentMethod()  {}

type Checkout struct {
	TotalCents int64
	Method     PaymentMethod
}

func (c *Checkout) GetMethod() PaymentMethod {
	if c != nil {
		return c.Method
	}
	return nil
}

func (c *Checkout) GetCard() *CardPayment {
	if m, ok := c.GetMethod().(*CardPayment); ok {
		return m
	}
	return nil
}

func NewCardCheckout(total int64, number string) *Checkout {
	return &Checkout{TotalCents: total, Method: &CardPayment{Number: number, LimitCents: 50000}}
}

// Covered returns how much of the total the payment method covers.
func Covered(c Checkout) int64 {
	switch m := c.Method.(type) {
	case *CardPayment:
		if m == nil {
			return 0
		}
		return min(c.TotalCents, m.LimitCents)
	case *GiftCard:
		if m == nil {
			return 0
		}
		return min(c.TotalCents, m.BalanceCents)
	case CashPayment:
		return c.TotalCents
	}
	return 0
}

// CardCheckouts counts the checkouts that a card pays for.
func CardCheckouts(cs []Checkout) int {
	n := 0
	for _, c := range cs {
		if _, ok := c.Method.(*CardPayment); ok {
			n++
		}
	}
	return n
}

// SettingInt reads a setting from decoded JSON or from Go code.
func SettingInt(v any, fallback int64) int64 {
	switch x := v.(type) {
	case int64:
		return x
	case int:
		return int64(x)
	case bool:
		if x {
			return 1
		}
		return 0
	}
	return fallback
}

// SettingText reads a setting that has to be a text.
func SettingText(v any) (string, error) {
	s, ok := v.(string)
	if !ok {
		return "", errors.New("setting is not a text")
	}
	return strings.TrimSuffix(s, "\n"), nil
}

// Export writes to a file, or nowhere if there is none.
type Export struct {
	w    io.Writer
	rows int
}

func NewExport(w io.Writer) *Export { return &Export{w: w} }
func (e *Export) Enabled() bool     { return e != nil && e.w != nil }
