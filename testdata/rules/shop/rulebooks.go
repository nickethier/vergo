package shop

import (
	"errors"
	"strings"
	"sync"
)

// GiftPolicy says which gift messages the shop prints.
type GiftPolicy struct {
	MaxLength int    // 0 for the length of a card
	Greeting  string // the start of every message, if set
	OneLine   bool
	Quiet     bool // no exclamation marks
}

var (
	ErrNoMessage  = errors.New("the card needs a message")
	ErrLongCard   = errors.New("the message does not fit on the card")
	ErrNoGreeting = errors.New("the message starts without the greeting")
	ErrLineBreak  = errors.New("the message has more than one line")
	ErrLoud       = errors.New("the message is too loud")
)

const cardLength = 120

type giftCheck func(message string) error

func hasMessage(message string) error {
	if len(message) == 0 {
		return ErrNoMessage
	}
	return nil
}

func fitsCard(limit int) giftCheck {
	return func(message string) error {
		if len(message) > limit {
			return ErrLongCard
		}
		return nil
	}
}

func without(mark string, problem error) giftCheck {
	return func(message string) error {
		if strings.HasSuffix(message, mark) {
			return problem
		}
		return nil
	}
}

// CheckGiftMessage returns the first problem of a message.
func CheckGiftMessage(message string, policy GiftPolicy) error {
	checks := []giftCheck{hasMessage}
	if policy.MaxLength > 0 && policy.MaxLength < cardLength {
		checks = append(checks, fitsCard(policy.MaxLength))
	} else {
		checks = append(checks, fitsCard(cardLength))
	}
	if policy.Greeting != "" {
		checks = append(checks, func(message string) error {
			if !strings.HasPrefix(message, policy.Greeting) {
				return ErrNoGreeting
			}
			return nil
		})
	}
	if policy.OneLine {
		checks = append(checks, without("\n", ErrLineBreak))
	}
	if policy.Quiet {
		checks = append(checks, without("!", ErrLoud))
	}
	for _, check := range checks {
		if err := check(message); err != nil {
			return err
		}
	}
	return nil
}

// RuleOrder is what the rule book of discounts looks at.
type RuleOrder struct {
	Cents   int
	Items   int
	Member  bool
	Country string
}

type discountRule struct {
	name    string
	applies func(RuleOrder) bool
	cents   func(RuleOrder) int
	last    bool // no later rule applies
}

func percent(n int) func(RuleOrder) int {
	return func(o RuleOrder) int { return o.Cents / 100 * n }
}

func fixedCents(cents int) func(RuleOrder) int { return func(RuleOrder) int { return cents } }

var discountRules = []discountRule{
	{name: "export", applies: func(o RuleOrder) bool { return o.Country != "NL" }, cents: fixedCents(0), last: true},
	{name: "member", applies: func(o RuleOrder) bool { return o.Member }, cents: percent(10)},
	{name: "bulk", applies: func(o RuleOrder) bool { return o.Items >= 20 }, cents: percent(5)},
	{name: "large", applies: func(o RuleOrder) bool { return o.Cents > 100_00 }, cents: fixedCents(5_00), last: true},
}

// DiscountFor adds up the discounts that apply. It also returns the name of the
// last one.
func DiscountFor(o RuleOrder) (cents int, name string) {
	if o.Cents <= 0 {
		return 0, ""
	}
	for _, r := range discountRules {
		if !r.applies(o) {
			continue
		}
		cents += r.cents(o)
		name = r.name
		if r.last {
			break
		}
	}
	return cents, name
}

// surcharges are for the ways to pay.
var surcharges = map[string]func(cents int) int{
	"cash":    func(int) int { return 0 },
	"card":    func(cents int) int { return cents / 50 },
	"invoice": func(cents int) int { return max(cents/20, 2_50) },
}

// PayBy returns the price with the surcharge.
func PayBy(method string, cents int) (int, error) {
	surcharge, ok := surcharges[method]
	if !ok {
		return 0, errors.New("the shop does not take " + method)
	}
	return cents + surcharge(cents), nil
}

// ScanDesk runs the command that a scanner sends.
type ScanDesk struct {
	mu       sync.Mutex
	commands map[string]ScanCommand
	unknown  ScanCommand
	before   []func(ScanCommand) ScanCommand
}

// ScanCommand returns the new number of items.
type ScanCommand func(items int) int

var ErrTaken = errors.New("the desk has this command")

func NewScanDesk() *ScanDesk { return &ScanDesk{commands: map[string]ScanCommand{}} }

// On adds a command. A name can have only one.
func (d *ScanDesk) On(name string, run ScanCommand) error {
	d.mu.Lock()
	defer d.mu.Unlock()
	if _, taken := d.commands[name]; taken {
		return ErrTaken
	}
	d.commands[name] = run
	return nil
}

func (d *ScanDesk) Otherwise(run ScanCommand) { d.unknown = run }

// Around adds a wrapper. The first one is on the outside.
func (d *ScanDesk) Around(wrap func(ScanCommand) ScanCommand) { d.before = append(d.before, wrap) }

func (d *ScanDesk) Scan(name string, items int) int {
	d.mu.Lock()
	run, ok := d.commands[name]
	d.mu.Unlock()
	if !ok {
		run = d.unknown
	}
	for i := len(d.before) - 1; i >= 0; i-- {
		run = d.before[i](run)
	}
	return run(items)
}

func atMost(limit int) func(ScanCommand) ScanCommand {
	return func(next ScanCommand) ScanCommand {
		return func(items int) int { return min(next(items), limit) }
	}
}

func neverNegative(next ScanCommand) ScanCommand {
	return func(items int) int { return max(next(items), 0) }
}

// ScanBasket is the number of items after a scan at a desk of this shop.
func ScanBasket(command string, items, limit int, returns bool) int {
	desk := NewScanDesk()
	desk.Around(neverNegative)
	desk.Around(atMost(limit))
	desk.Otherwise(func(items int) int { return items })
	_ = desk.On("add", func(items int) int { return items + 1 })
	_ = desk.On("clear", func(int) int { return 0 })
	if returns {
		_ = desk.On("return", func(items int) int { return items - 1 })
	}
	return desk.Scan(command, items)
}
