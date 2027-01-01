# Milestone 96 — Method calls on sealed interfaces
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m96_sealed/probes.go) · [Contracts and proofs](../../../testdata/conformance/m96_sealed/verify/) · [Conformance suite](../../../testdata/conformance/m96_sealed/suite.yaml) · [Differential test](../../../internal/core/sealed_test.go)

[Milestone 93](milestone-93.md) models an interface as one of the types that the code mentions, or some other type. A method call on it was rejected, because the other type could do anything. Many interfaces have an unexported method so that only their own package can implement them. Vergo now lists the types of such an interface and turns a method call into a choice between them.

## What the proofs establish

* **Area** runs the method of the type in the interface. It panics for a nil interface, and for a nil pointer to a type that has its methods on the value.
* **AreaOr** returns its second argument for a nil interface.
* **Tag** has a case for every type and a panic after them. Its model has no panic.
* **Paid** calls a method of exported types, under the assumption below.

The contracts cover linux/386 and linux/amd64.

## The model

The structure is the one from Milestone 93, with a field for every type that implements the interface. A type with methods on the value appears twice, because a pointer to it implements the interface too. `Kind` is 0 for nil and n for the nth type. It has no other value, so a path that has excluded all but one type knows the type. Such an interface is marked `Sealed` in the IR.

A method call splits the path: first nil, which panics, then one type after the other. Each side calls the Go method of its type.

## Why this is sound

An unexported method is not enough by itself. Another package can embed one of the types and get the method with it:

```go
type half struct{ sealed.Plan }

func (h half) Price() int64 { return h.Cents / 2 }
```

This compiles, and `half` implements the interface with a method that Vergo has not seen. The [test files](../../../testdata/conformance/m96_sealed/foreign_test.go) do it in four ways. There are two cases.

* **Checked.** To embed a type, another package needs an exported name for it: a type, an alias, a struct that embeds it, or an interface with the method. If no exported name in the package leads to a type with the method, the list is complete. `reflect.StructOf` makes no types with unexported methods. The report states this as `sealed_interfaces`.
* **Trusted.** Otherwise Vergo assumes that no other package does it, and the report states the assumption `trusted_interfaces`. Vergo loads the packages of the module, without their tests, and rejects the call if one of them has such a type. It makes the assumption only for an interface whose methods are called where the type is not known, and only if the function has no model without it.

A test file in the package can add a type as well. That type is in the list if Vergo loads the tests, as it does for Go rules.

The search for types covers named types, types inside functions and structs without a name. Vergo lists only the first kind, and only if they are not generic. It rejects the call if there is another one.

## Model boundary

| Probe | Use |
|---|---|
| ExportedField | A type from another package of the module, [cheap](../../../testdata/conformance/m96_sealed/cheap/cheap.go) |
| LocalType, UnnamedType, GenericType | A type that Vergo does not list |
| NoUnexportedMethod | An interface that any package can implement |
| Promoted | A method that a type gets from an embedded field |
| Recursive | A type that holds a value of the same interface |
| MethodValue | A method of an interface that is used as a value |

## Effect on the benchmarks

The [32-module benchmark](../../module-coverage.md) rises by one function, from 1010 to 1011 of 5,476. Its modules are mostly libraries with interfaces that anyone can implement, or with types that hold their own interface again. The gain is for application code.

The [rules benchmark](../../rule-coverage.md) gains five rules about a promotion that is one of several types. Four are proved, and `vergo try` finds an input that breaks the fifth, which is false on purpose. That makes 131 of 140.

## Checks

The oracle compares 133 compiled Go calls per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. They cover every type, nil interfaces and nil pointers. Eight Go functions outside the model are rejected. IR that drops the mark or adds a type to the list fails validation. Each target has a source challenge that the frozen contract rejects.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestSealedInterface'
go test -count=1 ./cmd/vergo -run 'TestConformance/m96|TestSealedRules'
```
