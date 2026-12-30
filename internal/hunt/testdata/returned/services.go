package returned

import (
	"errors"
	"fmt"
	"slices"
	"time"
)

// Code as it is in services: checks of an order, layers around a handler, and
// the times of a job.

type order struct {
	items    int
	price    int
	discount int
	country  string
}

type check struct {
	name string
	run  func(order) error
}

type policy struct {
	maxItems int
	strict   bool
	blocked  []string
}

var errEmpty = errors.New("the order is empty")

func (p policy) checks() []check {
	list := []check{
		{"items", func(o order) error {
			if o.items == 0 {
				return errEmpty
			}
			if o.items > p.maxItems {
				return fmt.Errorf("too many items: %d", o.items)
			}
			return nil
		}},
		{"discount", func(o order) error {
			if o.discount < 0 || o.discount > o.price {
				return errors.New("discount out of range")
			}
			return nil
		}},
	}
	list = append(list, check{name: "country", run: func(o order) error {
		if slices.Contains(p.blocked, o.country) {
			return errors.New("not delivered to this country")
		}
		return nil
	}})
	return list
}
func (p policy) review(o order) (string, error) {
	for _, c := range p.checks() {
		if err := c.run(o); err != nil {
			return c.name, err
		}
	}
	return "", nil
}

func Review(items, price, discount, most int, country string) (string, bool) {
	p := policy{maxItems: most, blocked: []string{"X", "YY"}}
	name, err := p.review(order{items, price, discount, country})
	return name, errors.Is(err, errEmpty)
}

type handler func(path string, user int) (int, string)
type layer func(handler) handler

func logged(count *int) layer {
	return func(next handler) handler {
		return func(path string, user int) (int, string) {
			*count++
			return next(path, user)
		}
	}
}
func signedIn(next handler) handler {
	return func(path string, user int) (int, string) {
		if user <= 0 {
			return 401, ""
		}
		return next(path, user)
	}
}
func under(prefix string) layer {
	return func(next handler) handler {
		return func(path string, user int) (int, string) {
			if len(path) < len(prefix) || path[:len(prefix)] != prefix {
				return 404, ""
			}
			return next(path[len(prefix):], user)
		}
	}
}
func layers(private bool, prefix string) []layer {
	all := []layer{under(prefix)}
	if private {
		all = append(all, signedIn)
	}
	return all
}
func chain(h handler, all ...layer) handler {
	for i := len(all) - 1; i >= 0; i-- {
		h = all[i](h)
	}
	return h
}
func show(path string, user int) (int, string) { return 200, path + "!" }

func Serve(path string, user int) (int, string) {
	h := chain(show, layers(true, "/a")...)
	return h(path, user)
}

type clock struct{ hours, minutes, seconds uint }
type clocks func() []func() clock

func at(h, m, s uint) func() clock { return func() clock { return clock{h, m, s} } }
func all(first func() clock, more ...func() clock) clocks {
	return func() []func() clock { return append([]func() clock{first}, more...) }
}
func (c clock) time(zone *time.Location) time.Time {
	return time.Date(0, 0, 0, int(c.hours), int(c.minutes), int(c.seconds), 0, zone)
}

var errHours = errors.New("hours")

func dates(list clocks, zone *time.Location) ([]time.Time, error) {
	if list == nil {
		return nil, errEmpty
	}
	var out []time.Time
	for _, f := range list() {
		if f == nil {
			return nil, errEmpty
		}
		c := f()
		if c.hours > 23 {
			return nil, errHours
		} else if c.minutes > 59 || c.seconds > 59 {
			return nil, errBig
		}
		out = append(out, c.time(zone))
	}
	slices.SortStableFunc(out, func(a, b time.Time) int { return a.Compare(b) })
	return out, nil
}
func Dates(h, m uint) (int, int, bool) {
	list, err := dates(all(at(h, m, 0), at(12, 30, 5)), time.UTC)
	if err != nil {
		return len(list), -1, errors.Is(err, errHours)
	}
	return list[0].Hour(), list[1].Minute(), false
}
func DatesNil(h uint, none bool) (int, bool) {
	if none {
		list, err := dates(nil, time.UTC)
		return len(list), err == errEmpty
	}
	list, err := dates(all(at(h, 0, 0), nil), time.UTC)
	return len(list), err == errEmpty && list == nil
}
