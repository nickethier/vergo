# Milestone 140 — Options, filled slices and maps of pointers
Historical, not current behavior.

[Rules about ranges](../../../testdata/rules/shop/ranges_test.go) · [Ranges](../../../testdata/rules/shop/ranges.go) · [Rule tests](../../../cmd/vergo/prove_ranges_test.go) · [Options](../../../internal/hunt/testdata/options) · [Filled slices](../../../internal/hunt/testdata/fills) · [Loops over maps](../../../internal/hunt/testdata/extremes)

```go
var openEnd = []byte{0}

type RangeOption func(*RangeQuery)

func RangePrefix() RangeOption {
	return func(f *RangeQuery) {
		f.prefix = true
		if len(f.from) == 0 {
			f.to = openEnd
			return
		}
		f.to = afterPrefix(f.from)
	}
}

func InRange(key string, opts ...RangeOption) RangeQuery {
	f := RangeQuery{from: []byte(key)}
	if asksPrefix(opts) {
		f.limit = 100
	}
	f.apply(opts)
	return f
}

func RuleRangePrefixHasLimit(key string) bool { return InRange(key, RangePrefix()).limit == 100 }
```

Clients of databases and message queues often build a request like this: the caller lists options, and each option writes to one struct. The keys are slices of bytes that `copy` puts together. Vergo refused such code for four different reasons. This milestone removes them. It adds no assumption, but it widens the text of one, see [package variables](#package-variables-that-functions-return).

## Options that write to a struct

An option can now write to a struct that the code has made in any of these ways:

* a local variable whose address goes to the option, as in `opt(&f)`, or whose method runs the options;
* the result of a function such as `newQuery()`, which returns the address of a new struct;
* the result of a function that returns either a new struct or nil. The code can go on with it after a check for nil.

The fields can be slices of bytes, pointers to other new structs, numbers, strings and Booleans. The options must be known where the rule calls the function, as [before](milestone-68.md).

An option can test the same condition as the code that calls it. The model now leaves out a condition that the path has already tested. That makes models of code with many options much smaller.

## Slices that copies fill

```go
func SectionKey(section string, key []byte) []byte {
	out := make([]byte, len(section)+len(key))
	copy(out[copy(out, section):], key)
	return out
}
```

`copy` can fill a new slice from a string or from several slices, one after the other. The place where the next copy starts can be the result of the copy before, a sum of such results, or a length such as `len(section)`. Vergo checks that the copies fill the slice completely and in order, and that nothing reads or changes it in between.

## Package variables that functions return

`afterPrefix` returns the package variable `openEnd` when the prefix has no end. Until now Vergo refused a package variable whose slice any function returns or passes on, because somebody could change its elements. It now follows a slice of numbers, strings or Booleans through the package: through results, fields, arguments and local variables. If a function of the package could write an element, the message names it. The variable stays refused in that case.

Another package could still get the slice and change it, as it could for a variable with an exported name. The report already says that Vergo assumes that nobody does. Its text now also names code that gets the list from a function or a struct.

## Maps of pointers

```go
func collect(prices map[string]int) findings {
	all := make(findings)
	for key, price := range prices {
		all[key] = &found{at: &foundPlace{shelf: len(key)}, price: price}
	}
	return all
}
```

A map that the code makes can hold pointers to new structs, also if a loop fills it. Go visits a map in any order, so a loop over such a map must not depend on the order. Vergo now sees that for loops that look for the least or the greatest number, with an `if` or with `min` and `max`. The order does matter if the loop also keeps the key of that number, because two keys can have the same one. Vergo still refuses that.

## A wrong model

The new checks found a model that was wrong. It came with [milestone 127](milestone-127.md):

```go
x := make([]int, len(a))
copy(x, a)
each(n, func(i int) { x = append(x, i) })
return len(x)
```

If a function literal changes the variable, the model started with an empty list instead of the copy of `a`. The same happened for `x := maps.Clone(m)`, since before that milestone. A rule about such code could be proved although it is false. The model is right since [pull request 358](https://github.com/nickethier/vergo/pull/358), and [the smallest case](../../../internal/hunt/testdata/found/cloned.go) is part of the tests.

## Limits

* A struct that holds a list of its own type, such as an operation with a list of operations, has no model if the code reads that list. [Milestone 139](milestone-139-results.md) supports it in rules that write the list out.
* Rules that compare the end of a range with a key, such as `key < string(InRange(key, RangePrefix()).to)`, are accepted but stay `unproved`. So do rules about the least element of a map that a loop has filled, and rules that run a counting loop over the same map twice, such as `active(m) == active(m)`.
* A rule can be proved only if the options that it uses are written out. An option from an unknown caller has no model.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestLentTables|TestOptionPointers|TestClonesInFields|TestFilledLists|TestExtremesOfMaps'
go test -count=1 ./cmd/vergo -run TestRangeRules
go run ./internal/hunt -dir internal/hunt/testdata/options
```
