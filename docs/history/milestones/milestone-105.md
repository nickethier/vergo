# Milestone 105 — Calls to code that Vergo does not know
Historical, not current behavior.

[Model](../../../internal/core/unknown_calls.go) · [Lean definitions](../../../internal/core/Answers.lean) · [Test functions](../../../internal/core/testdata/unknown/unknown.go) · [Comparison with Go](../../../internal/core/unknown_calls_test.go) · [True and false rules](../../../cmd/vergo/prove_unknown_test.go) · [Search](../../../internal/try/fakes_test.go) · [Benchmark rules](../../../testdata/rules/shop/outside_test.go)

Most services get their store, client or clock from outside:

```go
type Store interface{ Get(id int) (int, error) }

func Fetch(s Store, id int) (int, error) {
	v, err := s.Get(id)
	if err != nil {
		return 0, err
	}
	return v * 2, nil
}

func RuleFetchError(s Store, id int) bool { v, err := Fetch(s, id); return err == nil || v == 0 }
```

Vergo rejected `Fetch`, because it does not know the code of `Get`. It now proves the rule for every store. The [guide](../../modules.md#calls-to-code-that-vergo-does-not-know) says what works.

## The model

A call to unknown code returns an *answer*. Lean sees an answer as an opaque function, of which a proof can use only that the result is in the range of its Go type:

```lean
opaque answerBool (key : List (BitVec 8)) (part : Nat) : Bool
```

The part says which result this is, or which field of it. The key says which call. No two calls of one run have the same key, so nothing links their answers. A key is a list with one entry for the call itself and one for each call and each pass of a loop around it:

- Each call in a function has a number, and adds it in front of the key of the function.
- A function that contains such calls gets its key as a hidden last input. The rule itself starts with the empty key.
- A loop keeps its key in a hidden variable, and each pass adds a 0 in front. No call has the number 0.

The interface or function itself becomes a Boolean, which is true if it is not nil. A call on nil is a panic. The inputs of a rule are not nil by assumption, but a `Service{}` in the code has a nil store, and its calls count as panics.

`time.Now()` is an answer too. `time.Since(t)` becomes `time.Now().Sub(t)`, and `time.Until(t)` becomes `t.Sub(time.Now())`, as the documentation of Go defines them. A time from outside is well formed, which the report states as `time_values`, so rules about it use the same [short definitions](milestone-102.md) as other times.

An error from outside can be any error, as in [milestone 100](milestone-100.md). If the code looks into it with `errors.Is` or `errors.As`, the report also states `trusted_errors`.

## Why this is sound

- **Different answers.** Validation follows the keys through the finished model. It rejects two calls with the same number, a pass that keeps the key of the last one, a function that starts with a new key, and an answer that the report does not list. The tests change models in each of these ways.
- **Facts about one call stay with it.** After `if s.Find(id) != nil`, the code may use that pointer, but a second `s.Find(id)` can return nil. Each call has its own identity while Vergo follows the paths.
- **What Vergo trusts is in the report.** The calls return, change nothing that the checked code uses, and the inputs of a rule are not nil. The report names every call, once for all rules.
- **No way to change the caller.** A pointer, slice, map or function cannot go to unknown code, also not inside an interface that the code looks into.
- **Known code stays known.** Vergo tries this model only for a function that it would otherwise reject. If the type behind an interface is known, or the function is a literal, Vergo still follows it or rejects the call. It never treats code that it can see as unknown.
- **Only rules use it.** A rule is a single run. A Lean contract could compare two runs of one function, whose first calls would have the same key, so `vergo add` and `vergo conform` refuse such functions.

The [tests](../../../cmd/vergo/prove_unknown_test.go) give Lean false rules without a search for failing inputs first. They include two calls that return the same, two calls of a function that asks, two passes of a loop, and code that forgot to set a function.

## The search for failing inputs

`vergo try` writes a type for the interface, or a function, that returns random values and remembers them. It can then run the rule again, and simplify the values one by one. The failure lists them in the order of the calls.

## Model boundary

| Go code | Why |
|---|---|
| `s.Fill(&x)`, `s.Send(xs)`, `s.Each(func(int) {})` | The code could change what it gets |
| `s.Index() map[string]int` | No answer for arrays, maps, functions and `any`. [Milestone 117](milestone-117.md) added slices and interfaces |
| A call beside a write to a slice, in a recursive function, or in `defer` and `go` | These models do not carry the key |
| `Fetch(fixed{}, 1)` in a rule | The type is known, but Vergo cannot follow it there yet |
| A call from inside the standard library | Go's own code relies on more than the types say |
