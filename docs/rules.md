# Write rules in Go

A rule is a Go function that says what must be true of your code for every input. Vergo finds rules the way `go test` finds tests, by name and signature.

To see the whole flow on a small bug first, run the [refund example](../examples/rules/refund).

```go
// pay_test.go
package pay

// A refund never exceeds what is left of the payment.
func RuleCanRefund(paid, refunded, req uint64) bool {
	if refunded > paid {
		return true // not a state we allow
	}
	return !CanRefund(paid, refunded, req) || req <= paid-refunded
}
```

- **Name.** `Rule` followed by a name that does not start with a lowercase letter. For example, `RuleÉtat` and `Rule_limit` qualify. A bare `Rule`, `Rulelimit` and methods do not.
- **Signature.** At least one input, no type parameters, not variadic, and a single `bool` result. Return `true` for inputs the rule does not cover.
- **Location.** A `_test.go` file, in the package or in its external `_test` package. Rules stay out of your binary and need no Vergo import. `go test` ignores them.

## Find a place to start

`vergo scan` picks up to three functions in your module that are most worth a rule and writes a first rule for each.

```console
$ vergo scan
Start with 1 function. Each rule below is a guess at what your code should do.

1. Discount (shop.go:53)

   // If no input is negative, neither is the result.
   func RuleDiscountNotNegative(cents, percent int64) bool {
       if cents < 0 || percent < 0 {
           return true // not covered by this rule
       }
       return Discount(cents, percent) >= 0
   }

Next, put a rule in a _test.go file next to the function and change it to say what you mean. Then run:
  vergo try .      looks for an input that breaks it. There is nothing else to install.
  vergo verify .   tries to prove it for every input. Needs Lean, which vergo setup installs.
```

You can stop after `vergo try`. It takes seconds, and `-save` keeps a failing input as a Go test. A proof is the next step, for rules where that is not enough.

- **A suggestion is a guess.** Vergo looks at the types, the name and the body of the function, not at what you meant. Some suggested rules are false for correct code. Run `vergo try`, look at the input it finds, and change the rule to say what you mean.
- **Rules that Vergo can model come first.** It checks this before it shows one, so `vergo rules` lists the rule as `ready`. Lean may still not prove it.
- **Then come rules that only `vergo try` can test.** If there are fewer than three of the first kind, scan adds functions that Vergo cannot model, and says so. `vergo rules` lists such a rule as `blocked`, and `vergo try` runs it like any other. `vergo try` calls the function thousands of times, so scan suggests only functions that seem to do nothing but compute. It leaves out a function if it, or something it calls, may touch files, the network or a package variable, starts a goroutine, or goes through an interface or a function value.
- **What comes first.** Functions with more decisions, integer arithmetic that can overflow, and exported functions rank higher. Getters, setters, generated code and functions that a rule already calls are left out.
- **Generated code is not checked.** Scan leaves out files marked `// Code generated ... DO NOT EDIT.` and says how many functions they hold. That saves most of the time in a project with a lot of generated code. Add `--generated` to check and list these functions too, or name one: `vergo scan ./api:Refund.GetCents`. The totals never include them. `--json` marks each one with `generated`. Its status is `skipped`, counted in `generated_skipped`, or with `--generated` the result, counted in `generated_candidates` and `generated_blocked`. Rules can call generated code as before.
- **Some functions do not fit every rule.** Vergo can model a function on its own and still not a rule that calls it from a loop. `vergo scan --all` and `vergo scan ./pay:CanRefund` say so below the function, and `--json` in `rule_limit`.

Use `vergo scan --all` to see every function and what blocks the others, or `vergo scan ./pay:CanRefund` for one function.

## List the rules

```sh
vergo rules                 # every rule in the module
vergo rules ./pay           # one package
vergo rules -run Refund     # names matching a regular expression
```

| Status | Meaning |
|---|---|
| `ready` | Vergo can model the rule and the code it calls. Nothing has been proved yet. |
| `blocked` | Vergo cannot model the rule or something it calls. The message leads to the first reason, also when it is in a function that your code calls. |
| `invalid` | A `RuleXxx` function in a test file has another signature. The command exits 1, so a mistyped rule is never skipped silently. |

A blocked rule often has more than one reason. `--all-blockers` lists them all, with those in the code that the rule calls:

```console
$ vergo rules --all-blockers -run Host
example.com/pay
  blocked  RuleHost(name string) bool
           pay/host_test.go:3:50: unsupported callee: Host(name): package variable lookups is not a known constant: Host can change it (pay/host.go:9)
           Vergo cannot model this rule or the code it calls yet. vergo try can still test it.
           Everything that blocks it:
             1. pay/host.go:9:2: package variable lookups is not a known constant: Host can change it
             2. pay/host.go:10:21: os.Getenv("REGION"): unsupported result internal/testlog.Interface
             3. pay/host.go:10:21: os.Getenv("REGION"): a loop cannot keep a value of this type yet: value (env_unix.go:66)
```

Vergo finds them by taking each one out of the code, in memory only, and asking the compiler again. If the list ends without a remark, Vergo can model the rest of the rule. If it says that the search did not get past the last one, there can be more. For a call into a library, the list has at most a few reasons from inside it. An entry marked "in this function on its own" is about a function whose calls Vergo had to take out, so it can be fine for the arguments that your code gives it. The search takes up to half a minute for each blocked rule, so select a few with `-run`. `vergo scan --all-blockers ./pay:Host` does the same for one function. In JSON, look for `blockers` and `blockers_complete`.

Listing does not need Lean and does not run your code. The status describes the active Go platform. Pass `--json` for the same report as data.

## Try to break a rule

`vergo try` calls each rule with thousands of inputs and looks for one that makes it return `false`, panic, or never finish. It then simplifies that input and prints it as Go.

```console
$ vergo try -run CanRefund
example.com/pay
  broken   RuleCanRefund

    RuleCanRefund(paid=1, refunded=1, req=18446744073709551615)
    = false

    req is the largest uint64
    pay_test.go:5:6
    Save it as a Go test with vergo try -run '^RuleCanRefund$' -save

0 passed, 1 broken, 0 not tried
```

Here `refunded+req` wrapped around to 0, so the code accepted a refund that is far too large.

- **`passed` is not a proof.** It means Vergo did not find a failing input. It cannot tell you that none exists.
- **`barely tested` says even less.** There was no failing input either, but fewer than 100 inputs, and at most a tenth of them, got past an early `return true` of the rule. So the rule was hardly checked. It does not count as a failure, and in JSON the status is `barely_tested`. Releases up to v0.4.1 say `passed` here.
- **It counts the inputs your rule skipped.** `10000 inputs, 9700 ended at an early return true` means that only 300 inputs reached the rest of the rule. When that is a tenth or less, Vergo also names the line where most of them stopped. Random inputs rarely fit a narrow condition such as "this text parses" or "these versions are consecutive". Take simpler inputs and build a valid value from them inside the rule, or raise `-n`. Vergo counts each `return true` in an `if` or `switch` before the last statement of the rule. It does not see a condition written as `!valid || ...`, a return inside a loop, or any return in a rule that ends in `return false`.
- **`-save` keeps the failure.** It writes a normal Go test next to the rule. The test fails under `go test` until you fix the code or the rule. If the failure needs a monotonic clock reading, the test takes one with `time.Now` and builds its times from it. If the code waits, the test runs it with a clock that skips such times, from [`testing/synctest`](https://pkg.go.dev/testing/synctest), which needs Go 1.25. If the code never ends, the test gives up after 5 seconds. When no test can repeat the failure, Vergo says why.
- **Runs repeat.** The same code and flags use the same inputs. Pass another `-seed` to try different ones, `-n` to try more, and `-time` to change the limit for each rule.
- **Large numbers can use up the memory**, as in `make([]int, n)`, and that ends the process. Vergo then tries that rule again with numbers from -4096 to 4096 and says so, and goes on with the rules after it.
- **It runs your code.** `vergo try` compiles the package's tests and calls your rules, so use it on code you trust. It does not run your tests or `TestMain`.
- **It does not need Lean.** It also works on rules that `vergo rules` lists as `blocked`, such as rules with two loops and slices of slices.

Inputs can be booleans, numbers, strings, slices, arrays, maps and structs of these, and pointers to such structs and to booleans, numbers and strings, also inside other structs, slices and maps. A map can have keys that are booleans, numbers or strings. Numbers, strings and characters in the rule and in the functions of its package that it calls, such as the `"DEV"` in `env["DEV"]`, are tried more often than others. Some inputs also depend on each other: two structs that differ in one field, a sorted list, or the texts `"a:"`, `"b"` and `"a"`, `":b"` when your code mentions `":"`. A pointer input is sometimes nil and sometimes the same as an earlier one, which is printed as `b=a`. An interface input holds one of the types that your code looks for in a type switch or assertion, or a type of your package that implements it. An `any` can also hold a Boolean, a number or a string. An `error` is nil, an error variable that your code mentions, such as `ErrNotFound` or `io.EOF`, a value of an error type that your package declares or that your code looks for, also with `errors.As`, or an error that your code has never seen. Some of them are wrapped with `fmt.Errorf` and `%w`. Errors that make `errors.Is` panic, such as a nil `*fs.PathError`, are left out. A `time.Time` input is a date, the zero time, a time far in the past or future, or a time with a monotonic clock reading as `time.Now` returns it. Several times in one input are often equal or close together. A `*time.Location` is nil, `time.UTC`, `time.Local` or one of two fixed zones. Vergo [writes the code behind other interfaces and functions itself](#code-from-outside). A [Protobuf message](#protobuf-messages) works like a struct. Vergo cannot make other pointers, channels, or other structs from another package with unexported fields. A rule with such an input is reported as `skipped`. When only a field of a struct has such a type, `vergo try` leaves that field at its zero value and names it below the result. Floating-point inputs include NaN, the infinities and -0. A rule that is only about ordinary numbers can start with `if math.IsNaN(x) { return true }`.

The command exits 1 if a rule is broken, skipped or invalid.

### Protobuf messages

A rule can take a message that `protoc-gen-go` generated, such as `*pb.Order`, also inside other inputs and as the result of a made-up store. The failure shows its fields:

```console
  broken   RuleShippedIsPaid

    RuleShippedIsPaid(o=&pb.Order{Status: pb.Status_SHIPPED, Payment: &pb.Order_Voucher{Voucher: "a"}})
    = false
```

- **Every field can be set or missing**, also a `oneof`, an `optional` field and a message inside a message. Enums mostly have one of their declared values, and sometimes a number that has no name, because a newer sender can use one.
- **A message looks like one that arrived over the network.** Its texts are valid UTF-8, and a list, a map or a `oneof` never holds a nil message. A message that is an input or a field can be nil. Its values are otherwise free, so a `timestamppb.Timestamp` can be out of range.
- **Messages with the opaque API are skipped**, because only their methods can set the fields. The open API, which `proto2` and `proto3` files use, works.

### Code from outside

If a rule gets an interface with methods or a function, `vergo try` makes one up that returns random values. The failure lists what it returned, in the order of the calls:

```console
  broken   RuleReserveSame

    RuleReserveSame(w=Warehouse whose Units returns 0, nil, then Units returns 1, nil, sku="", want=1)
    = false
```

Here the rule expected two calls to return the same. A rule that needs this can call once and keep the result.

`-save` writes a Go test with a small type that gives the same answers in the same order, and zero values after them:

```go
func (fake *fakeWarehouse1_5df3918b) Units(string) (r0 int, r1 error) {
	fake.unitsCalls++
	switch fake.unitsCalls {
	case 1:
		return 0, nil
	case 2:
		return 1, nil
	}
	return
}
```

The answers depend on the order of the calls and not on their arguments. If a fix makes the code call the methods in another order, check that the test still says what you mean.

`vergo try` skips a rule if it cannot make a result of some method, and does not make up an interface of the standard library that gets a pointer or a slice, such as `io.Reader`. A `context.Context` is `context.Background()` or one that is already canceled. If a method gets a function, `vergo try` calls it up to three times with random arguments, and the failure says with which.

`vergo verify` proves rules about such code [for whatever it returns](modules.md#calls-to-code-that-vergo-does-not-know). The report names the calls.

## Prove a rule

`vergo verify` with a package pattern proves rules for every input. It needs Lean 4.22.0, which [`vergo setup`](setup.md) installs.

```console
$ vergo verify ./...
example.com/pay
  proved   RuleCanRefund

1 proved, 0 broken, 0 unproved, 0 blocked (linux/amd64)
Proved means the rule holds for every input, according to Vergo's model of the code.
```

If the proofs take something for granted, lines that start with `Assumes:` follow. Read them, because a rule can be false where an assumption does not hold. One line names all structs with fields that your code never reads, which mostly come from generated code. `-assumptions` prints a line for each of them, with the fields. `--json` lists every assumption of each rule.

| Result | Meaning |
|---|---|
| `proved` | The rule holds for every value of its input types. Lean checked the proof. |
| `broken` | Vergo found a failing input, the same way as `vergo try`. |
| `unproved` | There is no failing input so far, and no proof either. The reason says whether more time could help. |
| `blocked` | Vergo cannot model the rule or something it calls, so it did not look for a proof. `vergo rules` says the same without Lean. |

You do not write any Lean. Vergo tries a set of standard proofs that handle comparisons, branches, overflow, products, division, bit masks, shifts by an unknown number of bits, constant tables, the order of strings, [searches in a string](modules.md#search-a-string), and calls to other functions. They also know what `Len`, `TrailingZeros` and `OnesCount` of `math/bits` return for 32 and 64 bits, and `Mul64`. A test such as `c/b != a` for a product `c := a * b` tells them whether it fits. They do not settle every true rule, so `unproved` does not mean that the rule is wrong.

- **Select rules** with `-run`, as in `vergo verify -run Refund`. Without a package pattern or `-run`, `vergo verify` checks the targets in `vergo.yaml` and no rules.
- **Each result appears when it is ready**, so the order can differ between runs. While you wait, a line on standard error says which rules are still running.
- **Each rule has a time limit** of two minutes with Lean, or five if it runs `url.Parse`. A rule that runs out of time is `unproved`, and the reason says so. Allow more with `-timeout`, as in `vergo verify -timeout 5m ./...`. A slow computer needs more time for the same proof. If the reason says that more time would not help, a longer `-timeout` changes nothing. `--json` has the time that Lean spent on each rule, in `lean_ns` and rounded `lean_seconds`. Vergo builds missing [proof library parts](setup.md#the-lean-install) outside the rule limit. The JSON result reports their total wall time in `proof_library.compile_ns` and lists requested builds in `proof_library.cache_misses`. Builds can overlap other proofs, so adding these times does not give the command duration.
- **In CI**, the command exits 1 unless every selected rule is proved. The [GitHub Action](github-action.md) runs it on pull requests.
- **It runs your code**, because it looks for a failing input before it tries a proof.
- **One platform.** Results are for the active Go platform. The size of `int` can change them.

### Rules with loops

A rule that contains a loop is proved only if the loop ends for every input. Vergo guesses what stays true on every pass, checks each guess with Lean, and looks for a number that gets smaller on every pass. This rule about a doubling delay is proved:

```go
func RuleBackoff(attempt int) bool {
	d := 100
	for i := 0; i < attempt; i++ {
		d *= 2
		if d > 30000 {
			return true
		}
	}
	return d >= 100 && d <= 30000
}
```

This works best when the loop compares and adds numbers, or looks at the elements of a slice or string in order. To say something about every element, loop over them or take an index as an input, as in `i < 0 || i >= len(xs) || xs[i] <= max`. For a map, take a key, as in `m[k] <= Max(m)`. A loop proof usually takes 3 to 20 seconds.

A function can also build a map in a loop, or use one to build a slice, as in functions that remove duplicates, index structs by a field, group them by one, merge two maps or count. Vergo guesses which keys the map has, where its values come from, how many elements had each key, which elements each group has, and which elements the slice has. Take a key or an index as an input, as in `i < 0 || j <= i || j >= len(out) || out[i] != out[j]`. Such a proof can take a minute.

A rule can also say with its own loop what the answer should be, and compare that with a function that loops:

```go
func RuleCountOver(xs []int, limit int) bool {
	want := 0
	for _, x := range xs {
		if x > limit {
			want++
		}
	}
	return CountOver(xs, limit) == want
}
```

Vergo follows two loops side by side, one pass each, and looks for facts that link them, such as two equal counters. This works when both loops go through the elements in the same order, even if one of them stops early. It also works for a rule without a loop that calls two such functions, as in `CountOver(xs, a) >= CountOver(xs, b)`. The rule's loop can also call a function that loops for each element, as in `if !Contains(xs, x) { return false }`. These proofs take 10 to 60 seconds. If one runs out of time, allow more with `-timeout`.

Vergo follows a loop that ends after at most 64 passes by itself, such as `for i := 0; i < 4; i++`, one pass at a time, also if such loops are nested or leave each other with `continue outer`. It then knows the exact result, so rules such as `Weeks(x) == 6*x` are proved in a few seconds. If the code in the loop decides something about the input, this works for up to 12 cases.

A loop can also be correct and slow, such as one that counts down from the largest `int`. `vergo try` reports it as `broken` because it did not finish. `vergo verify` reports it as `proved` when Lean shows that it ends, with a warning that it can take long.

Code that sleeps or waits for a timer, such as a retry with a pause, does not count as slow. Both commands try such a rule with a clock that jumps ahead as soon as all goroutines of the rule wait. A rule that waits for something that never happens is `broken`. `vergo try -save` writes no Go test for a rule that waits, because the test would wait for real.

A loop can also change a list, one element after the other, in a method or in a function that fills a new slice. These rules are proved:

```go
// Clamp lowers the quantity of every item that has more than most.
func RuleClamp(c Cart, most, i int) bool {
	if i < 0 || i >= len(c.Items) {
		return true
	}
	old := c.Items[i]
	c.Clamp(most)
	return c.Items[i].Qty <= most && c.Items[i].Name == old.Name
}

// Double makes a slice with two times each number.
func RuleDouble(xs []int32, i int) bool {
	ys := Double(xs)
	return len(ys) == len(xs) && (i < 0 || i >= len(xs) || ys[i] == 2*int64(xs[i]))
}
```

This loop has to go up by one and store at the index that it is at. A pass can store there more than once or read back what it stored, as in `out[i] = total / n; if i < total%n { out[i]++ }`. Rules about a loop that goes down, or that moves elements to other places, stay `unproved`.

A function can also keep some elements and leave out others. Vergo learns from the conditions around `append` what every kept element has in common:

```go
// UpTo appends each price that is not more than limit to a new slice.
func RuleUpTo(prices []int, limit int) bool {
	for _, p := range UpTo(prices, limit) {
		if p > limit {
			return false
		}
	}
	return true
}
```

If the loop appends one element for each element of its argument, Vergo also knows its place, as in `out[i] == users[i].Name`. A rule that no matching element was left out stays `unproved`.

A loop can also keep a struct, change it through its methods, or read from a `bytes.Reader`. Vergo then follows each field on its own. These rules are proved:

```go
// HighestBid returns a pointer to one of the bids, or nil.
func RuleHighestBidIsHighest(bids []Bid, i int) bool {
	return i < 0 || i >= len(bids) || HighestBid(bids).Cents >= bids[i].Cents
}

// TrendOf counts how often a price went up, down, or stayed the same.
func RuleTrendCountsAll(changes []int) bool {
	t := TrendOf(changes)
	return t.Up+t.Down+t.Same == len(changes)
}
```

For a loop that multiplies a number on each pass, as in `delay *= 2`, say how many passes there can be: `n < 0 || n > 10 || Delay(n) <= time.Hour`. Vergo then knows how large the number can get. Without a limit on `n` such a number wraps around, and the rule is usually false.

### Rules about texts that a loop builds

A function often builds a text piece by piece, with `append` to a `[]byte` or with `+=`. Vergo learns how such a text starts and ends, how long it is, and which bytes it can have. These rules are proved:

```go
// Lines ends every line with ";".
func RuleLinesStart(lines []string) bool {
	return len(lines) == 0 || strings.HasPrefix(Lines(lines), lines[0])
}

// Slug writes "-" for each space.
func RuleSlugNoSpace(s string) bool { return !strings.Contains(Slug(s), " ") }

func RuleRepeatLength(s string, n int) bool {
	return n < 0 || n > 100 || len(s) > 100 || len(Repeat(s, n)) == n*len(s)
}
```

- **Start and end.** Vergo knows what the first pass adds, and what the last pass adds if that does not depend on the pass, such as a separator.
- **Length.** It is known if every pass adds the same number of bytes.
- **Bytes.** Each appended byte has to be a constant, or be made from one byte of the input, also with a table such as `"0123456789abcdef"[c>>4]`. If the loop appends whole strings, such as `line`, Vergo does not know which bytes they have.
- **Elements.** The same works for a function that cuts a string into a `[]string`, as in a rule that no part is empty.

A rule about the end has to limit the length:

```go
func RuleLinesEnd(lines []string) bool {
	text := Lines(lines)
	return len(lines) == 0 || len(text) > 1<<56 || strings.HasSuffix(text, ";")
}
```

The strings in a slice can together be longer than an `int` can count, and Vergo's model has no limit for the text that they make. No computer can hold such a text, and one string is assumed to be [shorter than that](#rules-that-join-replace-or-change-case) if it has to be. Vergo assumes nothing about all strings of a slice together, so without the limit the rule stays `unproved`. A text that gets a fixed number of bytes for each pass, as in `Repeat("-", n)`, needs no limit.

`Upper(Upper(s)) == Upper(s)` also stays `unproved`.

### Rules about searches

Many functions look for something and return what they found, or shorten a string at a good place. These rules about such functions are proved:

```go
// The item that was found has the name that was asked for.
func RuleFindName(items []Item, name string) bool {
	it, ok := Find(items, name)
	return !ok || it.Name == name
}

// Wrap ends a line at strings.LastIndex(s[:limit], "\n"). No text gets lost.
func RuleWrapJoins(s string, limit int) bool {
	line, rest := Wrap(s, limit)
	return line+rest == s
}
```

Vergo learns from a loop what it found, and that the elements that it passed did not match. So it also proves that no item has the name when `Find` returns false. To say this in a rule, take an index as an input, as in `ok || i < 0 || i >= len(items) || items[i].Name != name`.

A rule can call the same function as your code, as in `Valid(s) == (len(s) < 100 && utf8.ValidString(s))`. Vergo then uses that both calls return the same result, and does not need to know what a function as long as `utf8.ValidString` does. It only has to show that the function ends without a panic.

Vergo knows more about UTF-8. These rules say that a text stays valid when it is cut or cleaned, and they are proved:

```go
func RuleShortTitleIsText(title string, most int) bool {
	return !utf8.ValidString(title) || utf8.ValidString(ShortTitle(title, most))
}

func RuleCleanIsText(s string) bool { return utf8.ValidString(strings.ToValidUTF8(s, "?")) }
```

It knows what `utf8.ValidString`, `utf8.DecodeLastRuneInString` and `strings.ToValidUTF8` return. A cut has to be before a byte that starts a character, as `utf8.RuneStart` tells. `utf8.Valid` for a `[]byte` is only known to end.

A rule can search the result of a search. If `Base` returns what comes after the last `/`, Vergo proves `!strings.Contains(Base(s), "/")` and `Base(Base(s)) == Base(s)`. A third search in the same rule, as in the extension of a base name, usually takes too long.

### Rules that split strings

A parser that uses `strings.Split` or `strings.SplitN` with a fixed one-byte separator is a good place to start with rules. These rules about a parser of `user@host` are proved:

```go
// The parts give back the input.
func RuleAddressJoins(s string) bool {
	a, err := ParseAddress(s)
	return err != nil || a.User+"@"+a.Host == s
}

// Accepted input contains the separator.
func RuleAddressNeedsAt(s string) bool {
	_, err := ParseAddress(s)
	return err != nil || strings.Contains(s, "@")
}
```

So are rules about the number of parts, about one part, as in `!strings.Contains(Last(path), "/")`, and about reading back text that the rule joins from clean parts. A function can also loop over the parts, but Vergo proves fewer rules about it. `strings.SplitAfter` has no automatic proof yet.

A function can also put the first parts together again:

```go
func RangeOf(code string) string {
	parts := strings.Split(code, "-")
	for i, part := range parts {
		if trimNumber(part) != part {
			return strings.Join(parts[:i], "-")
		}
	}
	return code
}

func RuleRangeStartsCode(code string) bool {
	return strings.HasPrefix(code, RangeOf(code))
}
```

Vergo knows that such a text starts the text that was split. This works if `strings.Join` gets the separator of `strings.Split` and the first parts, with or without the start of the next part.

These proofs always assume that strings are shorter than 2<sup>56</sup> bytes, and `vergo verify` says so. `strings.Split` computes `len(s)+1`, which would wrap around for a string of the greatest length that an `int` can hold. No computer can hold such a string. There is no automatic proof for 32-bit targets.

### Rules that ignore case

Settings are often compared with a constant, as in `strings.EqualFold(s, "false")`. These rules about a function `Off` that does so are proved:

```go
func RuleOffAcceptsFalse(s string) bool { return s != "False" || Off(s) }

func RuleOffFirstLetter(s string) bool {
	return !Off(s) || s[0] == 'f' || s[0] == 'F' || s[0] == '0'
}
```

The second argument has to be a constant with only ASCII characters. A function can compare with several constants, or call `strings.EqualFold` for each element of a slice. A rule about two unknown strings, as in `strings.EqualFold(a, b) == strings.EqualFold(b, a)`, stays `unproved`, and so does one with the constant first.

Do not write a rule about the length: `strings.EqualFold("fal\u017fe", "false")` is true, because `\u017f` is an old form of the letter s that takes two bytes. The Kelvin sign is a form of k in the same way.

### Rules that trim strings

These rules about functions that call `strings.TrimSpace` first are proved:

```go
func RuleNameEnd(s string) bool { n, ok := Name(s); return !ok || n[len(n)-1] != '\n' }

func RuleNameTwice(s string) bool { n, _ := Name(s); m, _ := Name(n); return m == n }

func RuleOn(v string) bool { return v != " True " || On(v) }
```

`On` compares the trimmed string with `strings.EqualFold`. A function can also trim each element of a slice. A rule about a longer string, as in `strings.TrimSpace(" "+s) == strings.TrimSpace(s)`, stays `unproved`, and so does one about a function that trims each part from `strings.Split`.

The first such rule on a computer takes about a minute longer, because Lean first checks what `strings.TrimSpace` returns.

Rules about `strings.TrimLeft`, `strings.TrimRight` and `strings.Trim` with constant characters are proved too, such as this one:

```go
func Unit(size string) string { return strings.TrimLeft(size, "0123456789") }

func RuleUnitNoDigit(size string) bool {
	unit := Unit(size)
	return unit == "" || unit[0] < '0' || unit[0] > '9'
}
```

The same goes for your own loop that shortens a string or a slice, as in `for len(s) > 0 && s[0] == '0' { s = s[1:] }`. A rule stays `unproved` if it trims a result again, as in `Unit(Unit(size)) == Unit(size)`, or if it says how the result of `strings.Trim` ends.

### Rules that build a text

A loop often puts a text together from pieces, with a `strings.Builder` or with `s += piece`. These rules about a function that writes `"- "`, the item and a line break for each item are proved:

```go
func RuleListStarts(items []string) bool {
	return len(items) == 0 || strings.HasPrefix(List(items), "- "+items[0])
}

func RuleListEnds(items []string) bool {
	list := List(items)
	return len(items) == 0 || len(list) > 1<<20 || strings.HasSuffix(list, "\n")
}
```

A rule about the end needs a limit on the length of the result, because an `int` has to hold it. Rules about the length of the text, and about bytes that it cannot have, are proved too.

### Rules that join, replace or change case

Vergo knows what `strings.Join`, `strings.Repeat`, `strings.ToLower`, `strings.ToUpper` and `strings.ReplaceAll` return. These rules are proved:

```go
func RuleJoinTwo(x, y string) bool {
	return strings.Join([]string{x, y}, ",") == x+","+y
}

func RuleSlugNoSpace(s string) bool { return !strings.Contains(Slug(s), " ") }

func RuleSlugNoCapital(s string, i int) bool {
	t := Slug(s)
	return i < 0 || i >= len(t) || t[i] < 'A' || t[i] > 'Z'
}
```

Here `Slug` returns `strings.ReplaceAll(strings.ToLower(s), " ", "-")`.

Go panics when an `int` cannot hold the size of the result, or the memory that it asks for. So these rules are not true for a string that is almost as long as an `int` can count. If Vergo finds no proof for every length, it tries again and assumes that strings are shorter than 2<sup>56</sup> bytes, which is far more than a computer can hold. `vergo verify` then says so.

A rule can also say that upper or lower case makes no difference to a function that splits a text into parts, as in `IsUnder(name, Upper(name))`. Here `Upper` is your own function with a loop that changes single bytes of a copy, and `IsUnder` finds where the parts start and compares them from the end. The loops have to run over the whole text in the same way for both texts, so the change must not make or remove a separator. Such a proof can take a minute.

Two kinds of rules still have to limit the length. For `strings.Join` of a slice, limit the number of elements and the length of each one, because a slice can hold one long string many times. For `strings.Repeat`, limit the count. Any limit that is small enough works.

`strings.ToLower` keeps the length of ASCII text only. Some other letters become longer or shorter: the Kelvin sign takes three bytes, and its lower case is the ASCII letter k.

`strings.Repeat` also panics for a negative count, so a rule has to rule that out:

```go
func Pad(s string, w int) string { return s + strings.Repeat(" ", w-len(s)) }

func RulePadWidth(s string, w int) bool { return len(s) > w || w > 100 || len(Pad(s, w)) == w }

func RuleRepeatLen(s string, n int) bool {
	return n < 0 || n > 100 || len(strings.Repeat(s, n)) == n*len(s)
}
```

Vergo also knows what a search for one byte finds in a text that your code has just put together. So it proves that `ReadLabel("/" + shelf + "/" + item)` gives back `shelf` and `item` if `shelf` has no slash.

The old text for `strings.ReplaceAll` has to be a constant of one byte. Everything here stays `unproved` for 32-bit targets.

About `strings.Fields(s)`, Vergo knows that there are at most `len(s)` parts, that no part is empty or longer than `s`, and that no part contains a space, a tab or a line break. This needs no limit on the length:

```go
func RuleWordsNotEmpty(s string) bool {
	for _, w := range strings.Fields(s) {
		if w == "" || strings.Contains(w, " ") {
			return false
		}
	}
	return true
}
```

It does not know which parts `s` has, so a rule such as `len(strings.Fields("go "+s)) > 0` stays `unproved`.

### Rules about numbers in texts

Vergo knows what `strconv.Itoa(n)` and `strconv.FormatInt(n, 10)` return: a minus sign for a negative number, and its digits without a zero in front. It proves rules such as these:

```go
func Key(shop, id int) string { return strconv.Itoa(shop) + ":" + strconv.Itoa(id) }

func RuleKeysDiffer(shop, a, b int) bool {
	return a == b || Key(shop, a) != Key(shop, b)
}
```

It uses that every text has at least one digit and that different numbers have different texts. A rule about the digits themselves stays `unproved`, and so does one about `Key(a, b) != Key(c, d)` for two pairs. Lean proves this for the code of Go 1.26 and Go 1.27 on 64-bit computers. It needs no new assumption. `fmt.Sprintf("%d", n)` gives the same text, but there Vergo [trusts the result](history/milestones/milestone-92.md). `strconv.AppendInt` and `strconv.AppendUint` with base 10 [add the same digits to a text](history/milestones/milestone-135.md#numbers-added-to-a-text).

Vergo also proves rules about code that reads a number with `strconv.Atoi` or `strconv.ParseInt` and then checks it, such as `n, err := ParseQuantity(text); return err != nil || n >= 1 && n <= 99`. It knows what `strconv.Atoi(s)` and `strconv.ParseInt(s, 10, 64)` return for every text: the empty text gives an error, a text without an error has only digits after an optional sign, and the text that `strconv.Itoa(n)` writes gives `n` again. For another base or size, the proof shows only that these functions return without a panic, and a rule that depends on which texts are numbers stays `unproved`.

### Rules about sorted lists

Two rules say what a function that sorts should do: the result is in order, and it has the same elements.

```go
func RuleSorted(items []Item, i int) bool {
	out := ByPrice(items)
	return i <= 0 || i >= len(out) || out[i-1].Price <= out[i].Price
}

func RuleSameItems(items []Item, x Item) bool {
	return len(ByPrice(items)) == len(items) &&
		slices.Contains(ByPrice(items), x) == slices.Contains(items, x)
}
```

A loop over the result, `slices.IsSorted` and `slices.IsSortedFunc` work too. So do rules about the first element, and about the first few elements as in `out[:n]`. Vergo [trusts Go's sort functions](modules.md#sort-a-slice), and the report says so.

For `[]float64`, `slices.Sort` puts NaNs first. A NaN is never `<=` another value, even itself. Check the earlier value before comparing two positions. If it is a number, so is every value after it.

```go
func RuleOrder(xs []float64, i, j int) bool {
	if i < 0 || i > j || j >= len(xs) {
		return true
	}
	ys := Ordered(xs) // clones xs and calls slices.Sort
	return math.IsNaN(ys[i]) || ys[i] <= ys[j]
}
```

The indices can be equal. Infinities compare in the usual order. Positive and negative zero compare equal, so the rule says nothing about which zero comes first.

A rule about elements that compare as equal stays `unproved` after `sort.Slice` and `slices.SortFunc`, because Go can put them in any order. If their order matters, compare a second field, or use a stable sort.

### Rules about lists, trees and recursion

Vergo proves rules about [lists and trees](modules.md#lists-and-trees) and about [functions that call themselves](modules.md#functions-that-call-themselves):

```go
func RuleInsertContains(t *Tree, key int) bool { return t.Insert(key).Contains(key) }

func RuleInsertSize(t *Tree, key int) bool { return t.Insert(key).Size() <= t.Size()+1 }

func RuleFact(n int) bool { return n < 0 || n > 20 || Fact(n) >= 1 }
```

It assumes that the statement holds for the smaller parts, and shows that it then holds for the whole. This works for one function, and for two functions on the same list or tree. A function that loops along a list counts too.

- Limit the input on both sides if a result can wrap around, as in the last rule.
- `vergo try` makes lists and trees of a few nodes. It does not make one that leads back to itself, which is what the proof assumes too.
- A rule stays `unproved` if it needs a product of two unknown numbers, such as `q*b+r == a` for a division that calls itself.

### Rules about hashes

A hash that mixes a number into a state should give different results for different numbers. Vergo proves this for one step, and for a struct whose fields are packed into one word:

```go
func Mix(h uint64, b byte) uint64 { return (h ^ uint64(b)) * 0x100000001b3 }

func RuleBytesDiffer(h uint64, a, b byte) bool {
	return a == b || Mix(h, a) != Mix(h, b)
}
```

The proof undoes the steps from the last one to the first. It can undo an exclusive or, a sum, a product with an odd constant, a rotation, `x ^= x >> 33` and `x += x << 10`. Two states with two different bytes can have the same hash, so a rule that says otherwise is false. Loops over a whole text are not covered.

### Rules about times

A rule can compare times, subtract them and add durations:

```go
func RuleNotExpiredAtOnce(user string, now time.Time, ttl time.Duration) bool {
	return ttl <= 0 || !NewSession(user, now, ttl).Expired(now)
}
```

Lists of times work like other lists, as an input, in a field and as a result:

```go
func InOrder(runs []time.Time) bool { return slices.IsSortedFunc(runs, time.Time.Compare) }

func RuleInOrder(runs []time.Time, i int) bool {
	return !InOrder(runs) || i < 1 || i >= len(runs) || !runs[i].Before(runs[i-1])
}
```

A rule and your code can use `time.Date`, `AddDate`, `Year`, `Month`, `Day`, `YearDay`, `Weekday`, `Clock` and `Hour`, and `In` with any location, for times in every time zone:

```go
func StartOfDay(t time.Time) time.Time {
	t = t.UTC()
	return time.Date(t.Year(), t.Month(), t.Day(), 0, 0, 0, 0, time.UTC)
}

func RuleDayStartsBefore(t time.Time) bool {
	year := t.UTC().Year()
	return year < 1 || year > 9999 || !StartOfDay(t).After(t)
}
```

- Vergo knows that a time zone always gives the same answer for the same moment, and nothing else about it. That is enough for a rule about opening hours in the time zone of a shop. A rule that needs more stays `unproved`, such as one that says that a day has 24 hours. If your code does not depend on a time zone, call `UTC()` first.
- Limit the year, as above. Go's calendar overflows about 292 billion years from now, so a rule such as "a week later is the same weekday" is false for some times.
- The model of dates needs a 64-bit target.

Go's times have a few surprises, and Vergo includes them:

- `t.Add(d).After(t)` is false for a positive `d` if `t` is close to the last time that Go can store. Limit the input, as in `t.Unix() < 0 || t.Unix() > 1<<40`.
- A time from `time.Now` also has a monotonic clock reading, which `UTC`, `time.Unix` and decoded times lack. `Before` compares these readings if both times have one, and the wall clocks otherwise. So a rule that mixes such times cannot rely on `a.Before(b) && b.Before(c)` implying `a.Before(c)`. For the same reason, a sorted list says nothing about two of its times that are not next to each other. If Vergo finds no proof of a rule about a sorted list or a binary search, it tries again and assumes that the times in the input have one order: if `a` is not after `b` and `b` is not after `c`, then `a` is not after `c`. This is only wrong if some times have a monotonic reading, others do not, and the two clocks put two times in a different order, for example because the wall clock was changed in between. `vergo verify` says so if a proof needs it.
- `==` also compares the locations and the monotonic clock readings, so it can be false for the same moment. Use `Equal`.

The report says that the proof assumes well-formed times, as package `time` makes them. It also says that Vergo's own tests, not this run, have proved its short definitions of Go's time functions. [Milestone 102](history/milestones/milestone-102.md#rules-about-times) explains both, [Milestone 128](history/milestones/milestone-128.md) is about lists of times, [Milestone 129](history/milestones/milestone-129.md) about dates, and [Milestone 133](history/milestones/milestone-133.md) about time zones.

### A steady clock

Some rules are only true if the clock never goes back:

```go
type Session struct{ End int64 }

func Open(ttl time.Duration) Session { return Session{time.Now().Add(ttl).UnixNano()} }
func (s Session) Ended() bool        { return time.Now().UnixNano() > s.End }

func RuleOldSessionEnded(ago time.Duration) bool { return ago <= 0 || Open(-ago).Ended() }
```

If Vergo finds no other proof, it tries again with the assumption `steady_clock`: the computer's clock is never turned back while the program runs, and it shows a time from 1970 to April 11, 2262. A later call of `time.Now` then never returns an earlier time, by the wall clock or by the monotonic clock. Two calls can return the same time. The report lists the assumption if the proof uses it. `UnixNano` and other numbers come from the wall clock, and a correction of the computer's clock can turn that back. Compare `time.Time` values if your code must not depend on that.

The assumption is only about calls of `time.Now`, `time.Since` and `time.Until` themselves. It says nothing about times in the input, a clock behind an interface or a function, calls in a loop or after one, or rules with a loop.

### Rules that say too little

A proved rule can still say too little. Vergo warns when a rule calls none of your code, when it is true whatever that code does, and when its own arithmetic can wrap around.

## Watch for overflow inside a rule

A rule uses Go arithmetic, so it can wrap around in the same way as the code it checks. If the code tests `used+n > limit`, a rule that compares `used+n` with `limit` agrees with it even when the sum has wrapped. Write the rule without the overflow, as in `n <= limit-used` when `used <= limit`.

A length can wrap around too, but only for a slice that no computer can hold. So `len(xs)+1` in a rule about `append`, or `64*len(words)` in a list of flags, makes a rule false for a slice that is almost as long as an `int` can count. If Vergo finds no proof for every length, it tries again and assumes that slices have fewer than 2<sup>56</sup> elements. `vergo verify` then says so. It does this only on 64-bit targets, and never for slices of empty structs such as `[]struct{}`, which take no memory and can be that long.

## Current limits

[Rule coverage](rule-coverage.md) shows which rules about a small example service Vergo can prove today.

- A rule can build a struct or take one as input, and [call its pointer methods](modules.md#pointer-methods-on-a-local-struct). It can also get the struct from [a constructor](modules.md#constructors) that returns a new one, or nil with an error that the rule checks first. Calls can be [chained](modules.md#chained-calls), as in `New().Limit(5).Name("all")`. A struct can have [fields that Vergo cannot model](modules.md#fields-without-a-model), as long as neither the rule nor your code uses them, except to set them in a constructor. A rule can also take [pointers](modules.md#pointer-inputs), as in `func RuleTake(a *Account, n int64) bool`. The proof covers nil, so the rule has to say what it expects then, as in `a == nil || ...`. Code that only reads can also [follow pointer fields](modules.md#pointers-that-may-be-nil), as in `c.GetLimit().GetMax()`, also through [lists and trees](modules.md#lists-and-trees).
- A rule and your code can read slices of numbers, strings, Booleans and structs, with an index of any integer type. The code can also build such a slice with `make`, a literal or `append`, and return it ([details](history/milestones/milestone-63.md)). It can fill the slice, or a copy that `append([]int(nil), xs...)` makes, with `out[i] = x` or `out[i].N = x`, and take the rest of any slice, as in `xs[1:]` ([details](history/milestones/milestone-75.md)). It can also shorten a slice, as in `xs[:n]`, and append to the shorter one ([details](history/milestones/milestone-76.md)), if nothing reads the elements that this overwrites. Methods such as `func (t *Tags) Add(tag string)` can change a slice too ([details](history/milestones/milestone-67.md)). A method can change an element of a slice in a field, as in `s.words[i>>6] |= bit` ([details](history/milestones/milestone-95.md)). A [helper can change a list](modules.md#helpers-that-change-a-list) of its caller, as `sort.Strings` does. The code can also [change lists in place](modules.md#lists-that-the-code-changes-in-place): append to a list in an element of another list, filter a list into its own memory, or write to what `strings.Split` returns. The rule stays `unproved` when it needs to know which elements a loop appended to a list in an element.
- A rule can use code that reads [a table](modules.md#read-a-table) such as `var grants = map[Role][]string{...}`, [copies a map or sorts its keys](modules.md#copy-a-map-and-sort-its-keys). It stays `unproved` when a loop fills the map whose keys are sorted, and when two different loops go through the same table.
- A rule can use your [generic functions and types](modules.md#generic-functions-and-types), `slices.Contains`, `slices.Index`, `slices.Equal` and `slices.Clone`. The rule itself cannot be generic: write one for each type that matters.
- A rule can [contain a loop](#rules-with-loops), call functions with loops, or do both. It stays `unproved` when a proof has to link three loops at once, when two loops go through the elements in different orders, when a loop uses the result of such a call as an index, when a loop calls a function that panics for some arguments, when loops are nested directly in one function, and when the proof needs a fact about the loops that Vergo does not guess. A rule that can loop over the same map twice is `blocked`, because Go can change the order in between.
- A rule can call code that [loops over an iterator](modules.md#loop-over-an-iterator) or [passes functions](modules.md#pass-a-function), also inside structs. Vergo proves such a rule about as well as one about the same code with ordinary loops. Many rules about `strings.SplitSeq`, and about loops over a map that a loop filled, stay `unproved`.
- A rule can compare, add, subtract, multiply and divide [floating-point numbers](history/milestones/milestone-72.md), and convert between them and integers. The report states the assumption that Go rounds each result to the nearest value. `math.Round`, `math.Floor`, `math.Ceil` and `math.Trunc` work too ([details](history/milestones/milestone-108.md#rounding)). On ARM processors, such as in a Mac with Apple silicon, code with a product as well as a sum or difference is `blocked` ([why](history/milestones/milestone-72.md)). A conversion to an integer type that cannot hold the number counts as a panic, because Go returns an unpredictable value. The rule stays `unproved` when the proof needs a fact about a floating-point sum in a loop. A NaN or an infinity makes many rules false, so say which inputs the rule is about, as in `!(price >= 0 && price < 1e9) || ...`.
- A rule can use `path.Clean`, `path.Join` and their relatives, also from `path/filepath` ([details](history/milestones/milestone-108.md#paths)). About `time.ParseDuration`, Vergo knows that it never panics, that the duration is 0 if there is an error, and what a constant such as `"1h30m"` stands for ([details](history/milestones/milestone-108.md#durations)).
- A rule can use `url.Parse`, `url.QueryEscape`, `url.PathEscape` and the functions that undo them ([details](history/milestones/milestone-111.md)). About `url.Parse`, Vergo knows that it never panics, that it returns either a URL or an error, and what a constant address stands for. It does not know what is in the URL of an unknown text. A rule that can call it more than once assumes that it gives the same answer for the same text, because Go's URL settings (GODEBUG) do not change while the program runs. The report says so. In such a rule, Vergo also knows that a text like `"https://" + host` has this scheme if it parses, that `"http://" + host` then parses too, and that both have the same host and path.
- A rule can get [interfaces and functions whose code Vergo does not know](modules.md#calls-to-code-that-vergo-does-not-know), as in `func RuleFetch(s Store, id int) bool`, and your code can call `time.Now()`, `os.Getenv`, `os.LookupEnv` and functions such as `rand.IntN`. A proof holds whatever these calls return. It cannot use that two calls return the same. For `time.Now()`, a proof may need [a steady clock](#a-steady-clock). A rule that passes its own type for such an interface is `blocked`, unless Vergo can follow the call to that type.
- A rule can take an error, and use `errors.Is`, `errors.As` and `err == ErrNotFound` ([details](modules.md#look-at-an-error)). The proof covers errors that your code has never seen. It can also say what [the message of an error](modules.md#read-the-message-of-an-error) is.
- A rule and your code can compare a slice or a map with nil, as in `if change.Tags != nil`, where nil means something else than an empty list ([details](modules.md#nil-and-empty)).
- A rule that calls a function that Vergo cannot model is `blocked`. `vergo try` still tests it.
- A rule can be about a function that [writes a text letter by letter](history/milestones/milestone-134.md), such as the code of an id: its length, how it starts, or which letters it never has.
- A rule can say that a key such as `kind + "/" + id` [gives the same parts](history/milestones/milestone-135.md) when `strings.Cut` or `strings.IndexByte` takes it apart. Say in the rule that `kind` has no slash, because the rule is false without it.
- Vergo proves most rules that shift, mask, add and compare whole numbers, such as packing fields into a word and reading them back, or setting bit `i`. Some rules with several products or quotients of unknown numbers, or with bits that mix many inputs, such as [a hash of a whole text](#rules-about-hashes), need a proof written by hand. To write one, put the rule in an ordinary Go file and [register it as a target](modules.md#first-property) with a Lean contract.
- Results are not stored, so `vergo status` does not show them.
