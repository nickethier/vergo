# Milestone 100 — Errors as values
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m100_errors/probes.go) · [Rejected functions](../../../testdata/conformance/m100_errors/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m100_errors/verify/) · [Conformance suite](../../../testdata/conformance/m100_errors/suite.yaml) · [Model](../../../internal/core/error_answers.go) · [Example rules](../../../testdata/rules/shop/failures_test.go)

Go code decides what to do from an error: try again, answer 404, name the wrong field.

```go
func ShouldRetry(err error) bool {
	return err != nil && !errors.Is(err, ErrNoParcel) && !errors.Is(err, context.Canceled)
}
```

Vergo used to know only whether an error is nil. It now models such functions and [Go rules](../../rules.md) about them. An error can be a parameter, a result, a struct field or the element of a slice. Code can

* look for an error variable with `errors.Is(err, ErrNoParcel)`,
* look for a type with `errors.As`, `errors.AsType`, a type assertion or a type switch, and read the value,
* compare an error with an error variable, as in `err == io.EOF`,
* wrap an error with `%w`, or in a struct whose `Unwrap` method returns a field.

## The model

An error stays a `Bool` where nothing asks more than whether it is nil. Otherwise it is an [interface value](milestone-93.md) that also holds the answers to what the code asks:

```lean
structure GoRecords.«Error» where
  «f_Kind» : BitVec 8
  «f_FieldErrorPointer» : GoRecords.«FieldErrorPointer»
  «f_Is_ErrNoParcel» : Bool
  «f_As_FieldErrorPointer» : Bool
  «f_In_FieldErrorPointer» : GoRecords.«FieldErrorPointer»
```

`Kind` is 0 for nil and n for the nth of the error variables and types that the code looks for. Any other `Kind` is an error that the code does not mention. The `Is` and `As` fields say what `errors.Is` and `errors.As` find in the errors that this one wraps, and `In` holds the value that `errors.As` finds there.

`fmt.Errorf("find %d: %w", id, err)` makes an error with another `Kind`, and its answers are those of `err`. So `errors.Is` finds in it what it finds in `err`, but `==` does not. The message is not modeled.

## Why this is sound

An error from outside can be any value of this structure. A proof therefore covers errors that Vergo has never seen, and every way to wrap the ones that it knows.

* **Fields that mean nothing.** The answers do not count for nil, or for a variable or type that wraps nothing. Only the generated functions for `errors.Is` and `errors.As` read them, after a look at `Kind`. Validation builds these functions again and compares them.
* **Error variables.** Vergo reads the declaration to see what a variable wraps. Two names for one error, as `fs.ErrNotExist` and `os.ErrNotExist`, are the same error. As before, reports state the assumption that no other package changes the variable.
* **Equal errors.** `errors.New` and `fmt.Errorf` return a new error each time, which equals no other. An error that holds a plain value can equal another one. Vergo rejects code that makes one if it also compares with a variable that holds a value of the same type.

* **Error methods.** Formatting an error calls its `Error` method. That method often quotes the error inside, as in `e.Op + ": " + e.Err.Error()`. Vergo accepts such a method if it has no loop, changes nothing and calls only methods that are harmless too. If the code also makes an error whose method is not harmless, Vergo rejects it.

Two assumptions are new in reports. `error_values` describes the model above. `trusted_errors` is about errors from outside the checked code. `errors.Is`, `errors.As` and `fmt.Errorf` call methods of these errors, which Vergo has not seen. It assumes that they always return, change nothing and answer the same each time. A report states it only where the code can ask about such an error or put it into another one. A test for nil and `err == ErrNoParcel` call no method and do not need it.

## Model boundary

| Use | Example |
|---|---|
| The message as a text | `return err.Error()` |
| A comparison of two errors that are both unknown | `a == b` |
| `errors.As` with an interface | `var t interface{ Timeout() bool }` |
| `errors.Join` and `errors.Unwrap` | `errors.Join(a, b)` |
| A method that sets an error field | `q.err = err` |
| A type with its own `Is` or `As` method, where the code makes one and asks about it | `errors.Is(Match{n}, ErrGone)` |
| An error field that is set after the struct was made | `s := &Step{}; s.Err = err` |
| An error inside a value that the code looks for | `s.Err` after `errors.As(err, &s)` |

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains fifteen rules about [parcels that cannot be delivered](../../../testdata/rules/shop/failures.go). Thirteen are proved. `vergo try` finds an input that breaks the other two, which are false on purpose.

`vergo try` now makes error inputs: nil, the error variables that the code mentions, values of its error types, and errors that the code has never seen, sometimes wrapped.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestError'
go test -count=1 ./cmd/vergo -run 'TestConformance/m100|TestErrorRules'
```

`TestErrorAnswers` calls 21 compiled functions with 32 errors, on 386 and amd64. Among them are nil, errors that wrap one, two or no others, results of `errors.Join`, and a type that has its own `Is` and `As` methods. The model must give the same results in Go and in both Lean definitions. The parts of an error that should mean nothing hold junk there. `TestErrorAnswerBoundary` changes the serialized model in ways that validation has to reject.
