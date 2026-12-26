package tally

import (
	"maps"
	"testing"
)

// TestMapsHaveNames shows what the rejected probes guard against. A write shows
// under every name of a map.
func TestMapsHaveNames(t *testing.T) {
	for name, got := range map[string]int{
		"AfterCall": AfterCall("a"), "AfterPick": AfterPick("a", false), "AfterGeneric": AfterGeneric("a"), "AfterPair": AfterPair("a"),
		"AfterWrap": AfterWrap("a"), "AfterValue": AfterValue("a"), "AfterCallInLoop": AfterCallInLoop([]string{"a"}),
		"InStruct": InStruct("a"), "ThroughStruct": ThroughStruct("a"), "InCopy": InCopy("a"), "InList": InList("a"), "InInterface": InInterface("a"),
		"InMethodValue": InMethodValue("a"), "Chosen": Chosen("a", false), "WrittenChoice": WrittenChoice("a", false),
		"Previous": Previous([]string{"a", "a"}), "Restarted": Restarted([]string{"a", "", "b"}), "Captured": Captured([]string{"a"}),
		"Address": Address("a"), "WriteResult": WriteResult(nil, "a"), "Raised": Raised("a"),
	} {
		if got != 1 {
			t.Errorf("%s: got %d", name, got)
		}
	}
	if !AfterSelf("a") || !Converted("a") || InStructLoop([]string{"a", "a"}) != 3 {
		t.Error("a write does not show under the other name")
	}
	if len(Deferred("a")) != 1 || len(Cleared("a")) != 0 {
		t.Error("a deferred write does not show in the result")
	}
	m := map[string]int{"a": 5}
	if Write(m, "a"); m["a"] != 1 {
		t.Error("the caller does not see the new value")
	}
	if Remove(m, "a"); len(m) != 0 {
		t.Error("the caller still has the entry")
	}
	if WriteCopy(map[string]string{"a": "0"}, "a") != "1" || WriteCopy(nil, "a") != "" {
		t.Error("OrDefaults returns its argument only if it has entries")
	}
	if !NilResult([]int{1}) || NilResult([]int{0}) || !NilSame(nil) || NilSame(m) {
		t.Error("nil and empty maps do not differ")
	}
	if got := Swapped([]string{"a", "b", "c"}); !maps.Equal(got, map[string]int{"b": 1}) {
		t.Errorf("Swapped: got %v", got)
	}
}

// TestMapOrder shows that a loop over a map does not follow the order of the writes.
func TestMapOrder(t *testing.T) {
	seen, differ := map[string]bool{}, false
	for range 1000 {
		xs := []string{"a", "b", "c", "d"}
		seen[FirstOwn(xs)], seen[FirstInCall(xs)], seen[FirstResult(xs)] = true, true, true
		differ = differ || !SameFirst(Count(xs))
	}
	if len(seen) < 2 || !differ {
		t.Error("every loop has the same order")
	}
}

// TestSharedMemory shows an append or a store through another slice.
func TestSharedMemory(t *testing.T) {
	if a, b := SharedRoom(); a != 2 || b != 2 {
		t.Errorf("SharedRoom: got %d, %d", a, b)
	}
	users, xs := []User{{}, {}, {}}, []string{"a", "a", "a"}
	if a, b := NotStored(users, ""); a[3].Name != "b" || b[3].Name != "b" {
		t.Errorf("NotStored: got %v, %v", a, b)
	}
	room := map[string][]int{"a": make([]int, 1, 2)}
	if AppendArgument(room, "a"); room["a"][:2][1] != 1 {
		t.Error("AppendArgument does not write behind the slice of the caller")
	}
	if got := StoreElement(xs, "a"); got != 7 {
		t.Errorf("StoreElement: got %d", got)
	}
	if last, at := Taken(xs, "a"); last[3] != -2 || at["a"][3] != -2 {
		t.Errorf("Taken: got %v, %v", last, at)
	}
	if a, b := SameGroup(xs, "a", "a"); a[3] != -2 || b[3] != -2 {
		t.Errorf("SameGroup: got %v, %v", a, b)
	}
	if a, b := TwoMaps([]string{"", ""}); a[""][5] != 1 || b[""][5] != 1 {
		t.Errorf("TwoMaps: got %v, %v", a, b)
	}
	if orders, _ := Overwritten([]int{1}, []int{2}); orders["a"].Items[0] != 2 {
		t.Errorf("Overwritten: got %v", orders)
	}
	// The entries in the order of the source would leave "80".
	if got := Overridden("port")["port"]; got != "8080" {
		t.Errorf("Overridden: got %s", got)
	}
}
