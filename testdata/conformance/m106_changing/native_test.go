package changing

import (
	"testing"
	"time"
)

// TestMapsHaveNames shows a write under another name of the map.
func TestMapsHaveNames(t *testing.T) {
	for name, got := range map[string]int{
		"Shared": Shared("a"), "Copied": Copied("a"), "ByValue": ByValue("a"), "After": After("a"), "InBoth": InBoth("a"),
		"Captured": Captured("a"), "InSlice": InSlice("a"), "Phi": Phi("a", true), "Global": Global("a"),
	} {
		if got != 1 {
			t.Errorf("%s: got %d", name, got)
		}
	}
	m := map[string]int{}
	if Given(&Cache{items: m}, m) != 1 {
		t.Error("an argument is not the map in the cache")
	}
	if (&Pair{m, m}).Both("b") != 2 {
		t.Error("two fields do not hold one map")
	}
	if n, _ := Old("a"); n != 1 {
		t.Error("an older name does not show the write")
	}
	if Kept("a") != 0 {
		t.Error("an older name shows a write to the new map")
	}
}

func TestNilMap(t *testing.T) {
	defer func() {
		if recover() == nil {
			t.Error("no panic")
		}
	}()
	(&Cache{max: 1}).Put("a", 1)
}

// TestLockedTwice shows that a second Lock never returns.
func TestLockedTwice(t *testing.T) {
	for name, f := range map[string]func(c *Counter) int{
		"Twice": (*Counter).Twice, "InCall": (*Counter).InCall, "Copy": (*Counter).Copy,
		"Move":  func(c *Counter) int { c.Move(c); return 0 },
		"Stays": func(c *Counter) int { c.Stays(true); return c.Get() },
	} {
		done := make(chan int, 1)
		go func() { done <- f(new(Counter)) }()
		select {
		case <-done:
			t.Errorf("%s returns", name)
		case <-time.After(50 * time.Millisecond):
		}
	}
}
