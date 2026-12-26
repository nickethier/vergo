package tables

import (
	"maps"
	"testing"
)

func panics(f func()) (yes bool) {
	defer func() { yes = recover() != nil }()
	f()
	return false
}

// TestNilClones shows the panics that the model could not see.
func TestNilClones(t *testing.T) {
	if maps.Clone(map[string]int(nil)) != nil {
		t.Error("the clone of a nil map is not nil")
	}
	one := map[string]int{"a": 1}
	for name, f := range map[string]func(){
		"NilClone": func() { NilClone(nil) }, "NilCopy": func() { NilCopy(nil, one) }, "NilLater": func() { NilLater(nil, []string{"a"}) },
	} {
		if !panics(f) {
			t.Errorf("%s: no panic", name)
		}
	}
	if len(NilClone(one))+len(NilCopy(one, one))+len(NilLater(one, nil)) != 3 || panics(func() { NilCopy(nil, nil) }) {
		t.Error("wrong copies")
	}
	if len(With(nil, "a", "b")) != 1 || len(Without(nil, "a")) != 0 {
		t.Error("wrong copies of a nil map")
	}
}

// TestOrder shows that the order of the visits changes these results.
func TestOrder(t *testing.T) {
	own, ties, differ := map[string]bool{}, map[string]bool{}, false
	names := []string{"a", "b", "c", "d"}
	for range 1000 {
		own[OwnOrder(names)[0]], ties[OwnTies(names)[0]] = true, true
		differ = differ || !TwoOrders(map[string]int{"a": 1, "b": 2, "c": 3})
	}
	if len(own) < 2 || len(ties) < 2 || !differ {
		t.Error("every loop has the same order")
	}
}

// TestWrittenTables shows how each table changes.
func TestWrittenTables(t *testing.T) {
	for name, c := range map[string]struct {
		read  func() bool
		write func()
	}{
		"Return":  {func() bool { return ReadReturned("a", 5) }, func() { Return("a")[0] = 5 }},
		"Store":   {func() bool { return ReadStored("a", 5) }, func() { Store("a") }},
		"Append":  {func() bool { return ReadAppended("a", 5) }, func() { Append("a") }},
		"Pass":    {func() bool { return ReadPassed("a", 0) == 1 }, func() { Pass("a") }},
		"Copy":    {func() bool { return ReadCopied("a", "y") }, func() { Copy("a") }},
		"Generic": {func() bool { return ReadGeneric("a", 5) }, func() { Generic("a") }},
		"Inner":   {func() bool { return ReadInner("x") == 5 }, func() { Inner("x") }},
	} {
		before := c.read()
		if c.write(); before || !c.read() {
			t.Errorf("%s: the table does not change", name)
		}
	}
	m := map[string]int{}
	if CopyArgument(m); len(m) != 1 {
		t.Error("the caller does not see the copy")
	}
	if Sum() != 3 || len(Positive(map[string]int{"a": 0, "b": 1})) != 1 || len(Floats(map[string]float64{"a": 1})) != 1 {
		t.Error("wrong results")
	}
}
