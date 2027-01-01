# Milestone 57 — Functions that return a new struct
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m57_new/probes.go) · [Contracts and proofs](../../../testdata/conformance/m57_new/verify/) · [Conformance suite](../../../testdata/conformance/m57_new/suite.yaml) · [Differential test](../../../internal/core/new_structs_test.go)

Go code often makes a struct in a constructor such as `func NewAccount(balance int64) *Account`. Vergo rejected every function with a pointer result, and every function or [Go rule](../../rules.md) that called one. Now a function can return a pointer to a struct that it made, and its callers can read, change and copy that struct.

## What the proofs establish

* **Spend** is a rule about an account that a constructor made. It holds for every balance and amount.
* **Open** changes the account that `New` returned and then returns it. The result has every change, and a bad slot panics.
* **Apart** gets two accounts from one call. A change to one leaves the other alone.
* **Copied** gets a changed copy from a value method. The original keeps its balance.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

A pointer matters to a caller for two reasons: it can be nil, and something else can reach the same struct. Neither applies to the pointers that Vergo accepts here.

* Every `return` names a struct made in the function, or the result of another function that Vergo accepts for the same reason. So the pointer is not nil.
* The function uses the address only to read or write fields, to copy the struct, to call its methods and to return it. It cannot store the address, capture it or pass it on. So nothing else holds the address when the function returns.
* One `return` cannot name the same struct twice. So two results are two structs.

The model of the function therefore returns the contents of the struct, and the caller treats them as a struct in its own variable ([Milestone 49](milestone-49.md)). A caller that compares the pointer is rejected, because the model has no address.

The IR lists the results that are pointers. The validator replays the log of stores and calls, and checks that each such result has the contents that the log left in a struct of its own. In a caller, it checks that each struct starts from one call result and that no result starts two structs.

`vergo verify` and `vergo explain` state the assumption that goes with a pointer result: the caller gets a non-nil pointer to a struct that nothing else can reach, and the model does not describe the address. A slice in the struct can still share memory with an argument, as in `Wrap`. Vergo rejects code that writes through such a slice. `vergo conform` compares the struct behind the pointer.

## Model boundary

These stay outside:

* a function that can return nil, also when it returns an error beside it
* a function that returns its receiver, an argument, a global or a variable that can hold different structs
* a struct with a field that Vergo cannot model
* a loop in the constructor or in its caller
* a caller that takes pointers
* a method with a pointer receiver that returns a new struct
* pointers to anything but a declared struct type without type parameters

The [32-module benchmark](../../module-coverage.md) rises from 416 to 425 accepted functions of 5,476. Lean accepts the model of each of the nine. The [rules benchmark](../../rule-coverage.md) gains three rules about constructors. Vergo proves the first. The second needs a nil result beside an error, and the third needs a constructor of a struct with a map.

## Checks

The oracle compares 246 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They include wrapped balances, two structs from one call, a slice field and panics. Forged IR that loses a write before the return, returns one struct twice, or starts two structs from one result fails validation. Each target has a source challenge that the frozen contract rejects. Tests also check that Lean does not prove a rule that expects two new structs to change together.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestNewStruct'
go test -count=1 ./cmd/vergo -run 'TestConformance/m57|TestVerifyNewStructRules'
```
