# Milestone 81 — Pass package tables and functions to other functions

[Go functions](../../testdata/conformance/m81_tables/probes.go) · [Rejected functions](../../testdata/conformance/m81_tables/rejected.go) · [Contracts and proofs](../../testdata/conformance/m81_tables/verify/) · [Conformance suite](../../testdata/conformance/m81_tables/suite.yaml) · [Tables](../../internal/core/static_data.go) · [Functions](../../internal/core/known_function.go) · [Differential test](../../internal/core/static_data_test.go)

Code that handles text calls `strings.TrimSpace`, `strings.EqualFold` and `unicode.ToLower` almost everywhere, and Vergo rejected every such function. Their Go source passes tables of characters to other functions, and even returns pointers into a table. Vergo now follows both, so **it translates all three from that source and assumes nothing new about them**. It works the same way for a table of your own.

## What the proofs establish

* **Space** calls `unicode.IsSpace`. It is true for exactly the 25 characters that Unicode calls white space.
* **Parcel** calls a method on a pointer to a table, which passes a part of the table to a loop. The proof states the fee for every weight.

Both contracts say how much fuel is enough. They cover linux/386 and linux/amd64.

## How it works

**Arguments.** A package variable can hold a slice, or point to a struct that its declaration spells out, such as `var parcels = &tariff{...}`. When a call passes that slice or pointer, or a declared function, the called function gets a separate model for that argument, without a parameter for it. The model reads the table as in [milestone 64](milestone-64.md). A slice with constant bounds, as in `t.bands[1:]`, works too.

**Results.** A search such as `find(plans, name)` returns the address of an element, or nil. In the model, that pointer is the position of the element, or -1. Each read through it checks the position, so a read through nil panics as in Go. The caller can read fields, compare the pointer with nil and pass it on.

**Long tables.** A read by position in a slice or array with more than 32 elements looks it up in a list, instead of a chain of tests. Tables can have 1,024 elements.

## When a table is a constant

A pointer can go anywhere, so it is not enough to look at the uses of the variable. Vergo looks at every function of the package, and at every use of the struct types in the table. The table is a constant only if no function of the package can

* store into such a struct or an element of a slice of them, unless it is in a local variable of its own,
* hand a pointer or a slice that leads to one to `append`, `copy`, a type conversion, an interface, a generic function, a function value or another package,
* return one from an exported function or a function literal.

The struct types must be declared in the same package. Behind a pointer, a slice of numbers is rejected, because any `[]int` could share its memory. A variable that holds such a slice itself can go to functions that only read it, as in `among(regions, name)`.

## Trusted steps

Reports name each variable with the assumption of [milestone 64](milestone-64.md): nothing outside the Go code of its package changes it. Exported tables such as `unicode.White_Space` could be changed by another package, and Vergo does not look for that. The three functions of the standard library need no other assumption.

## Remaining rejections

| Probe | Use |
|---|---|
| ReadElement, ReadField, ReadPointer, ReadRange, ReadLate, ReadRaised, ReadRenamed | A function writes the table |
| ReadAppend, ReadCopy, ReadConvert, ReadGeneric, ReadCallback, ReadPrint | The table goes to code that could write it |
| ReadReturn, ReadWrap | An exported function returns it |
| ReadNumbers | A slice of numbers in the table |
| ReadMade | The declaration does not spell out the elements |
| Chosen | A variable that holds one of two tables |
| Changed | A slice with a computed bound |
| Kind | Two computed indexes |
| TwoTables, Passed | A function that returns a pointer into one of two tables, or from another function |
| Compare, Merged | Two pointers compared with each other |

`strings.ToLower` and `strings.ToUpper` build their result with a `strings.Builder` in a loop, which has no model yet.

`vergo verify` proves [Go rules](../rules.md#rules-that-ignore-case) about `strings.EqualFold` with an ASCII constant. It does not prove a rule that uses `strings.TrimSpace` yet, because Lean runs out of time on its loops. Such a rule is `unproved` instead of `blocked`, and `vergo try` tests it.

## Effect on the benchmarks

On the [32-module benchmark](../module-coverage.md), accepted functions rise from 713 to 727 of 5,476, for example the check for exported names in go-cmp and the search for a sub-command by name in cobra. None are lost. Lean confirmed that the generated model agrees with the extracted code for all 14, on both platforms. The [rules benchmark](../rule-coverage.md) has a new rule about `strings.TrimSpace`, which is modeled and not proved yet.

## Checks

The oracle compares 224 compiled Go observations per architecture with fresh and JSON-restored evaluation, then with executable and interpreted Lean. Each function also runs with one unit of fuel too few. Each target has a source challenge that the frozen contract rejects.
