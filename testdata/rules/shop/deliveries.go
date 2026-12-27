package shop

import (
	"errors"
	"fmt"
	"strconv"
	"strings"
)

// ParseGate reads the depot and the number of the gate, as in "north:12".
func ParseGate(text string) (string, int, error) {
	depot, number, ok := strings.Cut(text, ":")
	if !ok || depot == "" {
		return "", 0, errors.New("missing depot")
	}
	gate, err := strconv.Atoi(number)
	if err != nil || gate < 1 || gate > 400 {
		return "", 0, fmt.Errorf("bad gate %q", number)
	}
	return depot, gate, nil
}

// ParseWindow reads the hours of a delivery, as in "9-17" or "+9-17".
func ParseWindow(text string) (int, int, error) {
	first, last, ok := strings.Cut(text, "-")
	if !ok {
		return 0, 0, errors.New("missing -")
	}
	from, err := strconv.Atoi(strings.TrimPrefix(first, "+"))
	if err != nil {
		return 0, 0, fmt.Errorf("from: %w", err)
	}
	to, err := strconv.Atoi(last)
	if err != nil {
		return 0, 0, fmt.Errorf("to: %w", err)
	}
	if to < from {
		return 0, 0, fmt.Errorf("%d is before %d", to, from)
	}
	return from, to, nil
}

// PickupGate has a mistake for one gate that does not exist.
func PickupGate(text string) int {
	_, number, _ := strings.Cut(text, ":")
	gate, err := strconv.Atoi(number)
	if err != nil || gate < 1 || gate > 401 {
		return 1
	}
	return gate
}
