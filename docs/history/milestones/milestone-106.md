# Milestone 106 — Objects that change
Historical, not current behavior.

[Locks](../../../internal/core/locks.go) · [Maps in fields](../../../internal/core/held_maps.go) · [Structs from a store](../../../internal/core/handovers.go) · [Unchanged arguments](../../../internal/core/unchanged_copies.go) · [Test functions](../../../internal/core/testdata/changing/changing.go) · [Comparison with Go](../../../internal/core/changing_objects_test.go) · [A store that changes what it gets](../../../internal/core/handovers_test.go) · [Contracts](../../../testdata/conformance/m106_changing/probes.go) · [Rejected functions](../../../testdata/conformance/m106_changing/rejected.go) · [True and false rules](../../../cmd/vergo/prove_changing_test.go) · [Benchmark rules](../../../testdata/rules/shop/counters_test.go)

Caches, counters and services change their own state. Vergo rejected most of their methods, and now accepts these four kinds:

```go
func (c *Cache) Put(k string, v int) { // A map in a field, written under a lock.
	c.mu.Lock()
	defer c.mu.Unlock()
	c.items[k] = v
}

func (o *Order) Add(l Line) { // An argument that a loop reads.
	for i := range o.Lines {
		if o.Lines[i].SKU == l.SKU {
			o.Lines[i].Qty += l.Qty
			return
		}
	}
	o.Lines = append(o.Lines, l)
}

func Retry(n int, f func() error) error { // An error that a loop keeps.
	var err error
	for i := 0; i < n; i++ {
		if err = f(); err == nil {
			return nil
		}
	}
	return err
}

func (s *Service) Promote(id int) error { // A struct from a store, handed back.
	u, err := s.Store.Load(id)
	if err != nil {
		return err
	}
	u.Role = "admin"
	return s.Store.Save(u)
}
```

The guide says what works for [maps](../../modules.md#maps-that-a-method-changes), [locks](../../modules.md#locks) and [stores](../../modules.md#change-a-struct-from-a-store).

## Locks

A model describes one run without other goroutines, so a lock has no effect on it. Vergo leaves out the calls of `Lock` and `Unlock`, which is right only if they return. It therefore checks every function that the code can reach. Each function has to find the locks free that it takes, and leave them free on every path. While it holds a lock, nothing copies or replaces that lock, and nothing runs that takes a lock with the same declaration.

That the lock is free at the start is an assumption, `free_locks`, and reports state it.

## Maps in fields

Go writes to the map that a field leads to, so every other name of that map sees the change. The model keeps the entries in the field, and a write replaces them. That is right only while no other name is in use, which Vergo checks for all functions that the code can reach. A map with a second name, a map from the caller in a new struct, and two arguments that could hold the same map are errors.

The field becomes a record of two parts. `Made` says that the map is not nil, and `Entries` lists the entries. A write to a nil map panics in the model as in Go. A nil map with entries does not exist in Go, so the model empties such an input before it uses it.

Vergo uses this model only for a function that writes to such a map or compares it with nil. All other functions keep the simpler one.

## Structs from a store

Unknown code can keep a pointer, change what it leads to, and return it again. The [model for unknown code](milestone-105.md) returns copies, so it needs two rules, which Vergo checks along every path and through every call:

- After a write to a struct from outside, the code reads it only through the same variable.
- After the code hands over a pointer, it reads nothing that the pointer leads to.

Two names count as the same variable if their types allow it. The model does not say what the store received. The tests run the functions with a store that always returns the same pointer and overwrites every struct that it ever got.

## Model boundary

| Go code | Why |
|---|---|
| `m := c.items`, `d := *c` or `Cache{items: m}` beside a write | The map has a second name |
| `func (c Cache) Set(k string)` with a write | The caller's copy shares the map |
| `func Move(from, to *Cache)` with a write | Both can hold one map |
| `for k := range c.items` in code that writes to the map | The model has no order for the entries |
| `[]Cache` with a write to a map of an element | No model yet |
| A method that takes a lock and calls another one that takes it | It waits forever |
| A path that returns with the lock, or `TryLock` | The next call could wait forever, or its result depends on other goroutines |
| `u := load(1); v := load(2); u.ID = 1; return v.ID` | The store can return one pointer twice |
| `s.Store.Save(u); return u.ID` | The store can change `u` |

Some rules about these functions have no automatic proof yet. Examples are rules that find a line after `Order.Add`, and rules about the largest value that a map can hold after several changes.

## Checks

The oracle compares compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. It includes writes to nil maps, and panics that happen before and after a write. The rejected functions run in Go too, where the write shows under the second name. Each false rule in the tests fails for one input only, and Lean has to reject it without a search for that input.

This milestone also accepts functions that earlier ones rejected, in the suites of Milestones [20](milestone-20.md), [45](milestone-45.md), [51](milestone-51.md), [61](milestone-61.md), [79](milestone-79.md), [97](milestone-97.md) and [99](milestone-99.md).

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestChangingObject|TestHand'
go test -count=1 ./cmd/vergo -run 'TestConformance$/m106|TestChangingObjectRules'
(cd testdata/conformance/m106_changing && go test -count=1 .)
```
