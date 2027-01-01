# Milestone 50 — Methods on named numbers
Historical, not current behavior.

[Go methods](../../../testdata/conformance/m50_scalars/probes.go) · [Contracts and proofs](../../../testdata/conformance/m50_scalars/verify/) · [Conformance suite](../../../testdata/conformance/m50_scalars/suite.yaml) · [Differential test](../../../internal/core/scalar_methods_test.go)

Go code often gives a small type its own methods, as in `func (s State) CanEdit() bool` for `type State int`. Vergo rejected these methods and every function or rule that called one. It now accepts a value receiver of any named integer or Boolean type. Methods on named strings already worked.

## What the proofs establish

* **State.Next** calls `CanEdit` on the same value. Draft becomes Open, Open becomes Closed, and every other number stays as it is.
* **Level.Raise** adds two levels without passing 10, whatever the two values are. The sum cannot wrap around.
* **Climb** calls `Raise` in a loop. One visit for each step and one more are enough.
* **Cents.Share** returns an error exactly when there is nobody to pay, and otherwise the quotient rounded toward zero.
* **Job.Retry** calls `CanEdit` through an embedded field.
* **Job.Advance** is a pointer method that stores the result of a method on its own field. It changes the state and nothing else.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

A call copies the receiver, so the method cannot change the caller's value. The model passes it as the first argument, the way it already passed named numbers to ordinary functions. No IR operation, wire version or trusted step was added, and existing models do not change.

A named type is wider than its constants. `State(7)` is a legal value, so a proof covers it, and a rule that means only the declared constants must say so.

A loop could already call a function that takes and returns scalars. It can now also call such a method, under the same rule that the callee cannot panic.

## Remaining rejections

A pointer receiver on such a type was rejected too, until [Milestone 67](milestone-67.md).

| Probe | Use |
|---|---|
| Expression | A method expression, `State.CanEdit(s)` |
| Shown | Conversion to an interface, as for `fmt.Sprint(s)` |
| Phase.Half | A complex number as the receiver |
| ID.Valid | A generic receiver |

On the [32-module benchmark](../../module-coverage.md), accepted functions rise from 371 to 390 of 5,476. Lean confirmed that the generated model agrees with the extracted code for all 19 new ones.

`RuleClosedNotEditable` in the [rules benchmark](../../rule-coverage.md) goes from blocked to proved.

`vergo conform` and its exported regression tests convert the generated number to the named type before they call the method.

## Checks

The oracle compares 194 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include the smallest and largest `int`, values outside the declared constants, sums that would wrap, division by zero, and loops with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestScalarMethod'
go test -count=1 ./internal/conform -run 'TestRegressionScalarReceiver|TestNativeBinaries'
go test -count=1 ./cmd/vergo -run 'TestConformance/m50'
```
