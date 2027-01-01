# Milestone 108 — Paths, durations and rounding
Historical, not current behavior.

Go functions: [paths](../../../testdata/conformance/m108_path/probes.go), [durations](../../../testdata/conformance/m108_duration/probes.go), [rounding](../../../testdata/conformance/m108_round/probes.go) · Rejected functions: [paths](../../../testdata/conformance/m108_path/rejected.go), [durations](../../../testdata/conformance/m108_duration/rejected.go), [rounding](../../../testdata/conformance/m108_round/rejected.go) · Rules: [paths](../../../testdata/rules/shop/downloads_test.go), [durations](../../../testdata/rules/shop/timeouts_test.go), [percentages](../../../testdata/rules/shop/stock_test.go) · [math.Round in Go and in the model](../../../stdlib/math/round.lean)

Services clean paths, read timeouts and round percentages with the standard library:

```go
func SafePath(name string) string { return path.Clean("/" + name) }

func ParseTTL(s string) (time.Duration, error) { return time.ParseDuration(s) }

func Percent(done, total int) int {
	if total <= 0 {
		return 0
	}
	return int(math.Round(float64(done) / float64(total) * 100))
}
```

Vergo rejected all three. It now models them, and `vergo verify` proves rules about what they return.

## Paths

Vergo translates `Clean`, `Join`, `Dir`, `Base`, `Ext`, `Split` and `IsAbs` of package `path`, and the functions of the same names in `path/filepath` for Linux. `Clean` writes its result to a buffer that it only allocates when the result differs from the input. A model cannot follow that. So Vergo puts a simpler buffer in its place, which always holds the bytes written so far. It does this only if the source of the buffer is the one that it knows, in package `path` or `internal/filepathlite`. A test runs both buffers side by side through short sequences of calls.

The prover knows the result of `path.Clean` once and for all: which parts of a path it keeps, and how they are joined. So it proves these for every text:

* `path.Clean("/"+name)` starts with a slash, and has no `//` and no `/../`.
* The result of `path.Clean(p)` is never longer than `p`, or than one byte if `p` is empty.

It does not prove that a path with a user's `name` in the middle stays in a directory if that is false. `path.Join("/photos", name)` with the name `..` leads out of `/photos`. `vergo try` finds that name.

## Durations

`time.ParseDuration` has four loops, a fraction in floating-point numbers, and an error message that quotes the input. Vergo translates all of it. The hard part is the fraction: Go converts `x * (unit / scale)` to an integer, and the model panics if no integer can hold it. A [proof](../../../cmd/vergo/rule_duration.lean) shows that this number is never above 2^60.

`vergo verify` knows three things about a call:

* It ends without a panic.
* With an error, the duration is 0.
* For a constant, such as `time.ParseDuration("1h30m")`, the exact result.

It does not know which duration an unknown text stands for, so a rule such as "`5s` in front makes it longer" stays `unproved`. So does a rule that needs two functions to get the same duration from the same text. For texts, the proofs assume that a string is shorter than 2^56 bytes, and reports say so. They cover 64-bit targets.

## Rounding

`math.Floor`, `math.Ceil`, `math.Trunc` and `math.Round` are operations of the model, for `float64`. The [definitions](../../../internal/core/FloatArith.lean) work on the exact value of a number, and keep the sign of a zero, infinities and NaN.

* **Round** needs no assumption about what it does. A [proof](../../../stdlib/math/round.lean) shows that the source in the installed Go release returns the same as the definition for every argument, with an `int` of 64 and of 32 bits. `TestRoundSource` checks it.
* **Floor, Ceil and Trunc** are written in assembly for most processors. This milestone adds one named assumption: they return the whole numbers that their documentation describes. Every report about code that uses them states it. Tests compare the definitions with compiled Go.

The prover knows that the results are whole and in order, and lie within one of the argument (one half for `Round`). It proves that `Percent(n, n)` is 100, that a percentage of a part is between 0 and 100, that it does not fall when `done` grows, and that one page is enough for items that fit on it.

The same rules about `100 * float64(done) / float64(total)` stay `unproved`. There the product can already be rounded, and Vergo has no fact about how far the quotient is then from 100.

`int(math.Round(x))` still panics in the model if an `int` cannot hold the number, as [before](milestone-72.md). `Percent` with a huge `done` and a small `total` can do that.

## Model boundary

| Use | Why |
|---|---|
| `Duration.String` | It writes into an array through a pointer |
| `time.Parse` | Dates are not modeled |
| `filepath.Abs`, `filepath.EvalSymlinks` | They read the state of the system |
| A copy of the buffer of package `path` | Vergo knows only the original |
| The bits or the sign of a rounded number | They depend on which NaN the processor returns |
| `math.Modf` | It is assembly on some processors, and no assumption covers it |
| `f := math.Floor` that depends on a branch | Only a run can tell which function `f` is |

## Checks

* The path functions agree with compiled Go, the evaluator and both Lean models, on linux/amd64 and linux/386. The evaluator also tries every path of a few characters from a small alphabet.
* `time.ParseDuration` does the same, and the evaluator tries 600 random texts.
* The four rounding functions are compared on halves, both zeros, infinities, NaN, the numbers next to 2^52 and 2^53, and 3,000 random numbers. One run turns off the processor's rounding instruction, so that Go uses its other code.
* The prover tests hold rules that are almost true, such as `Percent` staying below 100, a path without two dots, or a duration that is never the longest one. All of them stay unproved.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test ./internal/core -run 'TestPath|TestShortPaths|TestDurations|TestWholeNumber'
go test ./cmd/vergo -run 'TestPathRules|TestDurationRules|TestWholeNumberRules|TestRoundSource|TestConformance$/m108'
```
