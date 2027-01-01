# Milestone 127 — Close small library gaps
Historical, not current behavior.

[Rules about stock and settings](../../../testdata/rules/shop/stockrooms.go) · [Rules about lists of functions](../../../testdata/rules/shop/rulebooks.go) · Suites: [maps](../../../testdata/conformance/m127_maps/probes.go), [functions](../../../testdata/conformance/m127_functions/probes.go), [library](../../../testdata/conformance/m127_library/probes.go)

This milestone removes several gaps that stopped ordinary code: maps whose elements are lists or maps, functions that the code collects before it calls them, writes to a log, and some functions of Go's library.

## Maps with lists, maps and interfaces

A struct can now have a map such as `map[string][]string`, `map[string]any` or `map[string]map[string]int`, and its methods can change it:

```go
func (s *Store) Receive(place, item string, n int) {
	row, ok := s.rows[place]
	if !ok {
		row = map[string]int{}
		s.rows[place] = row
	}
	row[item] += n
}
```

In Go, `row` and `s.rows[place]` are two names of one map, so a change through one shows in the other. The model has the contents of every inner map in the outer one, and a write to `row` replaces the entry. Vergo checks that each inner map is in one place only. It rejects a function that puts one row under two keys, copies the outer map with `maps.Clone`, or uses `row` after another call may have replaced it.

For a map from the caller, Vergo cannot see this. Reports then state two conditions: no inner map is under two keys, and adding to a list in the map writes to no memory that another list uses.

## Functions kept in lists, tables and structs

Vergo now follows functions that the code collects before it calls them. A list of checks can get some of them under a condition, a branch can choose a function, and a package variable can hold a table of rules or a map from names to functions. Methods can add functions to a struct, as in `chain.Use(trim).Use(lower)` or `mux.Handle("size", size)`, and a loop can wrap handlers from the last to the first. A call of a missing or nil function panics, as in Go.

Lists that grow in a loop are still rejected, and so are structs with functions that the code copies or passes on, and tables that other code can change.

The work also found a wrong model in earlier versions: after two appends to one list of functions, the second can overwrite what the first one added, but the model kept both. Vergo refuses such code now.

## Logs

A function can write to a log with `log.Printf`, `slog.Info` and the like, or through a logger in a struct. The model leaves the call out. A call through a nil logger panics. Lists of values, `slog` attributes, `logger.With` and `log.Fatal` are still rejected.

## Library functions

- `slices.Sort`, `min` and `max` work on floats, and `slices.Reverse` and `slices.Compact` on a slice that the function made.
- `strings.IndexAny`, `LastIndexAny` and `ContainsAny`, also in package bytes, `strings.Compare`, `unicode.In` and `unicode.IsPrint` work.
- `strings.Split`, `Contains`, `Index`, `Cut` and `Count` accept a text that is an input, as in `strings.Split(line, sep)`.
- `os.Getenv` and `os.LookupEnv` return an unknown text. A rule about them has to hold for every value of the variable.

## What Vergo assumes

Reports name each of these where a proof uses it:

- A read of an environment variable returns and changes nothing.
- `strings.Compare` returns what its documentation says. Its code is assembly on some processors. Tests compare it with Go.
- `strings.Index` finds the first position of any text, not only of a constant. This was assumed for constants before.
- Writing to a log returns and changes nothing that the checked code uses.
- The two conditions above about maps from the caller.

## Results

The [hunt for wrong models](../../testing-and-ci.md) now writes code with maps of lists and maps, lists of functions and logs, and compares the models with real Go. No difference is left.

Vergo accepts all seven longer functions that were written for this milestone, in the style of real services: checks of a message that depend on a policy, a table of discounts, commands of a scan desk, stock in several rooms, settings in layers, roles, and an audit that also writes a log. The rules are part of the benchmark. All 15 true rules about the first three are proved. Of the 16 true rules about the others, `vergo verify` proves 9. The rest need facts about loops over lists of unknown length, and about two changes of one inner map.

Scans of projects with many maps in structs take longer, because Vergo now looks into more of their functions. On one public project, a scan went from 10 to 20 seconds. On two others, the time is about the same.
