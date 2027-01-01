# Milestone 139 — Rules about configuration code
Historical, not current behavior.

[Example](../../../testdata/rules/shop/registry.go) · [Its rules](../../../testdata/rules/shop/registry_test.go) · [Rule tests](../../../cmd/vergo/prove_registry_test.go) · [How it works](../../../internal/core/unfold.go) · [Compared functions](../../../internal/core/testdata/unfolded/others.go)

```go
type Registry struct {
	prefix string
	limit  int
	log    *slog.Logger
}

func NewRegistry() *Registry {
	return &Registry{limit: 10, log: slog.New(&quietLog{})}
}

func (s *Registry) SetLimit(v any) {
	n, err := toWhole(v, strconv.Atoi)
	…
}

func RuleLimitOfAnyNumber(n int, m int32, on bool) bool {
	a, b, c := NewRegistry(), NewRegistry(), NewRegistry()
	a.SetLimit(n)
	b.SetLimit(m)
	c.SetLimit(on)
	return a.limit == n && b.limit == int(m) && (c.limit == 1) == on
}
```

Configuration libraries keep a logger that writes nothing, take values of any type, and convert them with generic functions, often from another module. Rules about such code had no model. This milestone extends the step that [milestone 137](milestone-137.md) added, which runs a rule with unknown inputs and writes down what is left as plain Go. It adds no assumption.

## What the step follows now

* **Loggers with a handler of the rule.** `slog.New(h)` and the methods of the logger run as the code of `log/slog` says. A handler whose `Enabled` returns false ends each call there.
* **Generic functions.** Their code goes into the rule with the type arguments in place, also if the function is passed on as a value, such as `parse[int]`.
* **Types of values in `any`.** `reflect.TypeOf(v)`, its `Kind` and `Name`, and comparisons of two types work if the rule shows which type `v` holds.
* **Code of other modules.** The step takes the source of a dependency as it takes the code of the module. It leaves alone the standard library, except `log/slog`.
* **Lists of structs that the rule writes out.** `Group(Read("a"), Group(Write(key))).Writes()` calls itself for the steps in each step. The step now knows such a list, so it sees where the calls end.

It tries the last two only if a rule has no model without them.

## Letters that `vergo try` tries

`strings.ToLower(strings.ToUpper(s)) == strings.ToLower(s)` is false for a few letters: "ı" becomes "I" and then "i". `vergo try` now uses "ı", "ſ", "\u212a" (the sign for kelvin) and "İ" in texts, so it finds that code treats two such keys as different, or as the same.

## An error in the check of a model

A rule with `n == n && int(m) == int(m)` ended with an error in Vergo itself. Rules rarely say that, but it is left if a rule compares what it stored with what it reads. The check of the model works now.

## Checks

The code that the step writes is compared with the original as compiled Go, with 400 inputs for each function. This milestone adds 25 functions with loggers, generic functions, types and lists, and three that the step has to refuse. The comparison of models with real Go in `internal/hunt` also ran with this step tried first for every rule, on its test packages and on 120 random functions. It found no difference.

A type that a generic function declares is another type for each instance of the function. The step refuses code that uses one.

## Limits

* A `map[string]any` whose values are maps again, at any depth, has no model. Configuration libraries keep `a.b.c` that way, so rules that set a nested key and read it back stay without a model.
* Package regexp has no model. A number in a text that a library checks with a regular expression stays without one too.
* A value of type `any` that the rule gets as an input has an unknown type, and the step cannot follow it into a function such as `cast.ToString`.
* A rule that reads back a number after `strconv.Itoa` and `strconv.Atoi` behind a function value has a model, but no proof yet.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestUnfolded'
go test -count=1 ./cmd/vergo -run 'TestRegistryRules|TestReflexiveRules'
```
