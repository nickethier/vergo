# Milestone 124 — Lists, arrays and structs changed in place
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m124_places/probes.go) · [Rejected functions](../../../testdata/conformance/m124_places/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m124_places/verify/) · [Conformance suite](../../../testdata/conformance/m124_places/suite.yaml) · [Lists in elements](../../../internal/core/element_slices.go) · [Filters](../../../internal/core/filtered_slices.go) · [Guide](../../modules.md#lists-that-the-code-changes-in-place)

Code in services often changes a list where it is, because that is short and needs no new memory. Vergo rejected most of it:

| Shape | Example |
|---|---|
| An append to a list in an element | `t.rows[i].vals = append(t.rows[i].vals, v)` |
| A filter that uses the memory of its input | `out := xs[:0]`, then `out = append(out, x)` in a loop over xs |
| A write to a list that a function returned | `parts := strings.Split(s, "."); parts[0] = "x"` |
| A local array as a buffer | `var buf [64]byte`, then `strconv.AppendInt(buf[:0], n, 10)` |
| An array that a loop changes | `counts[x]++` |
| The address of a local struct in any argument | `setMax(d, &c)` |
| A pointer to an element with method calls | `a := &b.accounts[i]`, then `a.Take(n)` |
| A pointer that a rule gets, with methods that replace a list | `q.Prune(now)` with `q.runs = kept` after a loop |
| The bytes of a text that a loop changes | `b := []byte(s)`, then `b[i] = c` in `for i, c := range b` |
| A list in a variable that the code both replaces and changes | `row = append(row, x); row[0] = y` |

All of them now work. So does `strconv.Quote`, which uses two of them.

## How it works

In a model, a list is only its elements. In Go, two slices can share an array, and then a change to one shows in the other. Vergo therefore checks that no function can see such a change, and the model needs no memory. There is no new operation in the IR. Until now this check gave up on most shapes above. It now follows them.

**Lists in elements.** An append may write behind the last element of the old list. Only a longer list sees that place, so just one thing can go wrong: a second append to the same old list. Vergo calls a list *separate* if nothing except an append through it extends the lists in its elements. A new list is separate as long as only full lists go into its elements, which the next append copies. Each append has to contain the results of all earlier ones, and its own result has to go back to the field that it came from.

**Filters.** The filter overwrites its input. That is right if the loop reads an element before anything can write it. Vergo compares two numbers for each step of the loop: the index that it reads and the length of the output. The output never gets longer than the number of elements that the loop has read. After the loop, nothing can read the input.

**Names for one list.** A loop over `t.rows` keeps the slice from before the loop, while the body changes `t.rows`. If nothing replaces the slice in between, both are the same list, and the model uses the current one. A loop variable that always holds the same slice as another one is left out for the check.

**Pointers to elements.** [Milestone 103](milestone-103.md) follows a call such as `b.accounts[i].Take(n)`. With `a := &b.accounts[i]`, a copy of the code keeps the index and uses the element itself in place of `a`. That is right only if `b.accounts` keeps its slice. Vergo looks at everything in the scope of `a` that could replace it, also in methods of `b` that the code calls there.

**Pointers of a rule.** Nobody looks at what an input of a rule points to when the rule is done. A copy of the rule therefore makes a copy of the struct right after the test for nil, and works on that. This is right only if no other input leads to the struct or a part of it. Vergo compares the types of all inputs to decide that, also lists and interfaces. Without a test for nil at the start, the first statement must read or write a field, so that nil panics in both.

**Copies of the code.** Some shapes need a copy of the function, as in [milestone 116](milestone-116.md). It has the code of a function that gets the address of a local struct in place of the call, or it moves a list from a variable to a struct. Vergo tries these copies only if a function has no other model.

## What the proofs establish

* **Grouped** groups numbers by their last digit. It returns the right number of groups and the length of the longest one, for every list of up to three numbers from 1, 11 and 2.
* **Kept** keeps exactly the positive numbers in their order, for every list of up to three numbers from -1 to 2.
* **Masked** replaces everything before the first dot, for every text of up to three characters from a letter and the dot.
* **Framed** returns the kind, the length and the body, for every body.
* **Units** passes the address of its struct to a method that changes three fields. The result is right for all numbers.

The contracts cover linux/386 and linux/amd64.

## Why this is sound

* **Forked** puts one list in two rows and appends to both. If the list has spare capacity, the second append overwrites what the first one added, so it is rejected.
* **Stale** reads the input after a filter. Go returns elements there that the filter has moved.
* **Ahead** appends two elements for each one that it reads, so it overwrites elements before the loop gets to them.
* **Lost** extends the list of a row twice, and the row gets neither result.
* A function that appends to a list in an element of an argument may write to memory of the caller. Reports say so, as they do for an append to the argument itself, and Vergo checks each caller that it models.

`internal/hunt` compares models with compiled Go on 386 and amd64. Seven new packages in [its test data](../../../internal/hunt/testdata), `writes`, `rows`, `filters`, `lent`, `pointers`, `inputs` and `bytes`, have about 260 functions for this, half of which Vergo has to reject. The tool can now also pass pointers to a rule. The random functions that it writes every night now have such code too. While this was developed, the comparison found two wrong models in the check of loop variables, which were fixed before the code was merged. An older test found a third one, which v0.3.0 to v0.4.0 also have. It has [a fix of its own](https://github.com/nickethier/vergo/pull/320).

## Larger functions

Small examples of each shape say little about real code, where one rule often meets several shapes. So 11 longer functions were written as in a service: a report with rows, a sorted table of routes, a pool of connections, a tag parser, a histogram and others, with 14 rules about them. Before this milestone, Vergo accepted 1 of the 14 rules. It now accepts 13 and proves 4 of them without help. The last one writes to lists in lists.

The proofs of the other nine reach the limit of two minutes. Most of them follow two or more loops that change the same list. The same holds for the [example shop](../../../testdata/rules/shop/ledger_test.go): of its 15 true rules about these shapes, Vergo proves 8. The others are examples for later work on the prover.

## Model boundary

| Probe | Use |
|---|---|
| Forked | An append to one list through two rows |
| Stale | A read of the input after a filter |
| Ahead | A loop that writes elements before it reads them |
| Lost | An append to the list of a row that the row does not get |
| Inner | A write to an element of a list in a row |

These stay unsupported too:

- `grid[i][j] = x` for a list of lists, and any write through a list of pointers.
- A pointer to an element that the code still uses after `b.accounts` got another slice.
- A filter of the result of another filter, and two filters that share one input.
- A helper that changes a list of its caller, as in `func fill(xs []int)`.
- Many nested writes in one pass of a loop, which make a model too large for Lean to check.
