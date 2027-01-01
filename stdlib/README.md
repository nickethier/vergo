# Proofs about Go's own library

These are rules for functions of Go's standard library, with proofs that the functions follow them. Most of them are about the source in the Go release that you have installed. A few are about a copy of it with small edits, because Vergo cannot read the original. The table says which, and a test makes each copy again from the installed release. When your code calls one of these functions, the proof is a reason to trust it.

## Check them

Run these commands from the root of this repository. You need Go and Lean 4.22.0.

```sh
go build -o /tmp/vergo ./cmd/vergo
sh scripts/verify-stdlib.sh /tmp/vergo         # everything, about 10 minutes
cd stdlib && /tmp/vergo verify math-floor      # one target
```

To check another Go release, set `GOTOOLCHAIN`, as in `GOTOOLCHAIN=go1.26.12`.

This does not run on every pull request, because it takes too long. It runs every night on both Go releases that Vergo supports. Pull request triggers are listed in [testing and CI](../docs/testing-and-ci.md). A [release](../docs/releasing.md) needs a nightly run that passes on its commit, so no release goes out with a broken proof.

## What is proved

[vergo.yaml](vergo.yaml) lists every target with its files. A target is one function, or several methods in any order. Unless the table says otherwise, a proof covers every input that a Go program can pass, on 64-bit and 32-bit processors.

| Package | Target | What the proof says |
|---|---|---|
| `cmp` | `cmp-compare` | `Compare` returns -1, 0 or 1 as `uint64` numbers are ordered |
| | `cmp-less` | `Less` is the order of `uint64` numbers |
| `crypto/sha256` | `sha256-sums` | The checksum is the one that the standard FIPS 180-4 defines, for a message of any length. So it depends only on the bytes, not on how they are divided over calls of `Write`, and a call of `Sum` does not change later results. The code always returns, without a panic. This is about [Go's source with a few changes](#sha-256), not about the assembly that runs on most processors |
| `encoding/binary` | `binary-little16`, `binary-little32`, `binary-little64` | Reading a number puts the first byte last, and panics if there are too few bytes |
| | `binary-big16`, `binary-big32`, `binary-big64` | The same with the first byte first |
| `errors` | `errors-new` | `New` never returns nil. It returns a pointer to a new struct |
| `fmt` | `fmt-number` | For `%d`, `%4d`, `%04d` and `%-4d`, with any width that `fmt` accepts, the code that writes a whole number always returns. It writes the decimal digits, the sign, and the zeros or spaces that fill the width. This is about [Go's source with a few changes](#numbers-in-fmt) |
| `image` | `image-point` | Any sequence of `Point.Add`, `Sub` and `Mul` gives the exact result, reduced to the size of an `int` |
| | `image-rectangle` | `Canon` sorts the corners, `Intersect` has exactly the common points, and `Union` is the smallest rectangle that holds both |
| `internal/bytealg` | `bytealg-count` | `CountString` returns how often a byte occurs in a string |
| | `bytealg-index-byte` | `IndexByteString` returns the first position of a byte, or -1 |
| `io` | `io-read-all-bytes` | `ReadAll` on a `bytes.Reader` always returns, with every byte that the reader has left and no error. It leaves the reader at its end. This is about [Go's source with a few changes](#reading-everything) |
| | `io-read-all-strings` | The same for a `strings.Reader` |
| | `io-read-limited-bytes` | `ReadAll` on `io.LimitReader(r, n)`, where r is a `bytes.Reader`, always returns, with the next n bytes, or all that are left if there are fewer, and no error. It moves r past exactly these bytes. This too is about [Go's source with a few changes](#reading-everything) |
| | `io-read-limited-strings` | The same for a `strings.Reader` |
| `math` | `math-floor` | `Floor` returns the largest whole number that is not above x, with the sign of x. Infinities and NaN stay as they are |
| | `math-ceil` | `Ceil` returns the smallest whole number that is not below x, in the same way |
| | `math-trunc` | `Trunc` drops the fraction, in the same way |
| `math/bits` | `bits-add64` | `Add64` returns the exact sum and carry, if the carry that it gets is 0 or 1 |
| `net/netip` | `netip-addr` | `Addr.Next` and `Addr.Prev` step through all addresses and stop at both ends |
| | `netip-is4` | `Addr.Is4` always returns, without a panic, and is true exactly for an IPv4 address |
| | `netip-parse-addr` | `ParseAddr` always returns, without a panic, for a text of any length. The address is valid exactly if there is no error. This is about an edited copy of Go's source, and does not cover `unique.Make`. The proof does not say which texts give an error, or which address comes back. [More below](#an-edited-copy-of-parseaddr) |
| | `netip-contains` | `Prefix.Contains` compares exactly the bits of the prefix, for well-formed values |
| | `netip-overlaps` | `Prefix.Overlaps` is true exactly if some address is in both, for well-formed values |
| | `netip-mask6`, `netip-bits-cleared`, `netip-bits-set` | These helpers set or clear exactly the right bits |
| | `netip-uint128` | Any sequence of the operations on `uint128` matches 128-bit numbers |
| `slices` | `slices-sort` | `Sort` always ends, and returns the same `uint64` numbers in order |
| | `slices-sort-func` | `SortFunc` always ends, and returns the same elements in the order of the comparison. Elements that compare as equal can change places. [More below](#sorting-other-types) |
| | `slices-sort-stable-func` | `SortStableFunc` always ends, and returns the same elements in the order of the comparison. Elements that compare as equal keep their order. [More below](#sorting-other-types) |
| | `slices-is-sorted` | `IsSorted` is true exactly for lists of `uint64` in order |
| | `slices-binary-search` | `BinarySearch` finds the first place for a number in a sorted `[]uint64` |
| | `slices-compact-func` | `CompactFunc` always returns, without a panic. It keeps the first element, and each other one unless it is equal to the one before it in the list that the function got. This holds for any comparison, also for one that contradicts itself. It covers `Compact` too, and is about [Go's source with a few changes](#removing-repeated-elements) |
| | `slices-compact-func-short` | The same for the shorter code that Vergo puts in place of `CompactFunc` |
| | `slices-insert` | `Insert` returns the elements before the place `i`, the new ones, and the rest, also if the new elements are in the same memory as the slice. It panics exactly if there is no place `i`. This is about [Go's source with a few changes](#inserting-into-a-slice) |
| | `slices-insert-short` | The shorter code that Vergo uses for `Insert` in rules gives the same |
| | `slices-reverse` | `Reverse` reverses a `[]uint64` |
| | `slices-compare`, `slices-contains`, `slices-equal`, `slices-index`, `slices-max`, `slices-min` | Each matches its definition on lists of `uint64` |
| `strconv` | `strconv-itoa` | `Itoa` always returns the decimal text: the digits without a zero in front, after a minus sign if the number is negative |
| | `strconv-quote` | `Quote` always returns, without a panic, a text that starts and ends with a double quote. This covers each text s for which `3*len(s)` fits an `int`: for a longer one, Go can panic. The proof does not say what is between the quotes |
| `strings` | `strings-cut-prefix`, `strings-cut-suffix` | `CutPrefix` and `CutSuffix` return the rest and whether the affix was there |
| | `strings-compare` | `Compare` returns -1, 0 or 1 in the order of `<` and `==`, for texts of any length. This is about the plain Go version. [Every processor uses assembly instead](#functions-written-in-assembly) |
| | `strings-index` | `Index` returns the first position of a text of any length, or -1. The function that does this is `Index` in `internal/stringslite` |
| `unicode/utf16` | `utf16-is-surrogate` | `IsSurrogate` is true exactly for U+D800 to U+DFFF |
| `unicode/utf8` | `utf8-valid-rune` | `ValidRune` is true exactly for the code points that UTF-8 can hold |

`time/source.lean` is different. When a rule uses `time.Time`, Vergo replaces the functions of package `time` by [short definitions](../docs/history/milestones/milestone-102.md), and this file proves that the source computes the same. `time/dates.lean` does this for the functions that use the calendar, such as `time.Date` and `AddDate`. `TestTimeSource` checks it on every pull request. `math/round.lean` does the same for `math.Round`, with `TestRoundSource`. The time proofs also show that `Time.Add`, `Time.UTC`, `time.Unix` and `time.UnixMilli` return a well-formed time, whose nanoseconds are below one billion. Vergo assumes this of the times that a rule gets as input.

## An edited copy of ParseAddr

Vergo cannot read `netip.ParseAddr` as it is, because it writes to a local array through a slice. So the target `netip-parse-addr` is about [parse.go](net/netip/parse/parse.go), which is Go's source after a short list of edits:

- the bytes are in slices, not in arrays, and `parseIPv4Fields` returns its four bytes, where Go's source writes them for its caller
- two parts of `parseIPv6` are functions of their own
- `clear` is a loop
- `encoding/binary` and `strings` stand for two internal packages that do the same
- an address holds its zone itself, and does not call `unique.Make`

[source_test.go](net/netip/parse/source_test.go) has every edit, with the reason why the code still does the same. No edit removes a step that could panic or run forever. Where an edit replaces such a step, the new one panics in the same cases. This is our argument, and Lean does not check it. A test applies the edits to the source of the installed Go release and requires the result to be exactly parse.go. Each edit has to fit in exactly one place, so a new Go release cannot change the code unnoticed. Another test compares parse.go with `netip.ParseAddr` on more than half a million texts.

What is not covered:

- **`unique.Make`**, which Go calls for an address with a zone, such as `fe80::1%eth0`. We assume that it returns.
- **The text of an error.** The proof only says whether there is one.
- **The search for `%`**, which is assembly on most processors. As in other proofs, Vergo assumes that it returns the first position.

Vergo's reports about `url.Parse` say that it assumes that `netip.ParseAddr` and `Addr.Is4` return without a panic. These two targets support that assumption. They do not remove it from the reports.

## Sorting other types

Vergo proves things about functions for one type at a time, but `slices.SortFunc` and `slices.SortStableFunc` work for every type and every comparison. The targets `slices-sort-func` and `slices-sort-stable-func` pick one case that stands for all others: a list of `uint64`, where the comparison looks only at the upper 32 bits.

Why is that enough? The code of these functions does not know what its elements are. All that it can do is move them and call the comparison. Take any list and any consistent comparison. Give each element a number: its rank in the order goes into the upper half, and its place in the list into the lower half. Elements that compare as equal get the same rank. The comparison of these numbers then gives the same answers, so the code makes the same moves, and what the proof says about the numbers is true of the elements.

This argument is ours, and Lean does not check it. It covers lists with fewer than 2<sup>32</sup> elements on a 64-bit processor. On a 32-bit one, the limit is 2<sup>30</sup> elements for `SortFunc` and 2<sup>29</sup> for `SortStableFunc`. It does not cover

- a comparison that contradicts itself, such as one that says a < b and b < a
- `sort.Sort` and `sort.Stable`, for which Vergo has no model

The same argument extends `slices-sort` from `uint64` to all types that `slices.Sort` accepts. That code is separate, but it too only moves elements and compares them.

### sort.Slice and sort.SliceStable

There is no target for these two, but the proofs above cover them too. Go makes their code and the code of `slices.SortFunc` and `slices.SortStableFunc` from one template. Only two things differ. Where package `slices` calls `cmp(data[i], data[j]) < 0`, package `sort` calls your function `less(i, j)`. And where package `slices` exchanges two elements, package `sort` calls a function that does it. `TestSortSliceSource` checks on every pull request that nothing else differs in the installed Go release.

So the proofs carry over if

- `less(i, j)` compares the elements at `i` and `j` of the slice that is sorted. Vergo refuses a rule where it does something else
- the function that exchanges two elements does just that. It is `reflectlite.Swapper`, which works on any type and which Vergo cannot read

## Errors from strconv

When your code puts an error of `strconv` into a message, Vergo assumes that the method `NumError.Error` returns and changes nothing. That method joins a few texts. The only real work is a call of `strconv.Quote`, and the target `strconv-quote` proves that it always returns. `TestNumErrorSource` checks that the method has nothing else in the installed Go release, and that the error inside always comes from `errors.New`, whose text is a field.

Two things are left to assume: that no other package replaces `strconv.ErrSyntax` or `strconv.ErrRange`, and that the text is short enough for `Quote`. On a 64-bit processor every text is.

## Reading everything

`io.ReadAll` reads into the room that is left behind the end of a slice. Vergo knows the bytes of a slice, but not how much room is behind them. So the four targets for `ReadAll` are not about Go's source as it is, but about [a copy](io/readall/bytes.go) with a few small changes. For example, the copy keeps the size of a block in a variable. The loop, the sizes that it asks for and the final joining are Go's own. [readall.go](io/readall/readall.go) lists every change and says why the result stays the same.

How do we know that the copy is right?

- [A test](io/readall/readall_test.go) makes the copy again from the installed Go release: from `ReadAll`, from the method `Read` of each reader and from the fields of each reader. `io.LimitedReader` is one of them. It fails if a character differs. `TestReadAllSource` runs it on every pull request.
- The same test compares the copy with Go's `io.ReadAll`, for lengths and limits around the ends of the blocks.
- That each change keeps the result is our argument. Lean does not check it.

Go can make a block larger than `ReadAll` asks for, and does so in different ways from release to release. The proof covers every choice. It covers every length and every position of the reader:

- After `Seek`, a reader can be past its end. The result is then empty, and the reader stays where it is.
- No method makes the position negative. If it were, Go would panic, and the proof says so.

With `io.LimitReader(r, n)`, the proof covers every limit n of type `int64`. With a limit of zero or less, the result is empty and nothing moves. Otherwise the reader r stops right behind the bytes in the result, so the code can go on reading there.

The proof does not cover

- other readers, such as a file, or a limit on top of another limit
- running out of memory
- a program that changes the bytes while `ReadAll` runs
- whether an empty result is nil. The test checks that it is not

When a rule of yours calls `io.ReadAll` on one of these readers, Vergo [assumes](../docs/modules.md) what the proof says: the same bytes, no error, and the same position and limit afterwards.

## Numbers in fmt

`fmt.Sprintf` finds out the types of its arguments while it runs, so Vergo cannot translate it. It [trusts](../docs/modules.md) a short definition of the result instead. But once `fmt` knows that it has to write a whole number, the rest is ordinary code. The target `fmt-number` proves that this code writes exactly what Vergo's definition says, for every number of 64 bits, signed or not.

The proof is about [number.go](fmt/number/number.go), which is a part of Go's `fmt/format.go` after a few edits:

- the text is in a slice, where Go's source has a pointer to it
- the padding is made first and then appended, where Go's source makes room and fills it
- other bases, a precision and the flag `#` are left out, because `%d` with a width does not use them
- the part that writes the digits is a function of its own

[number_test.go](fmt/number/number_test.go) has every edit, with the reason why the result stays the same. Lean does not check these reasons. The test makes the file again from the installed Go release and fails if a character differs. It also compares the result with `fmt.Sprintf`.

These steps come before the code in the proof, and Vergo still assumes them: `fmt` reads the format, finds the type of the argument, and passes on the number and the width.

### The message of fmt.Errorf

Vergo assumes that the message of an error from `fmt.Errorf` is the text that `fmt.Sprintf` writes, with `%w` in place of `%v`. There is no target for this, but `TestErrorfSource` checks it on every pull request. Both functions run the same code. In the installed Go release, `%w` differs from `%v` in two places only: `fmt` notes which argument it was, and it writes `%!w(...)` for something that is not an error, or for nil. What `fmt.Sprintf` writes is still an assumption, except for whole numbers.

## Removing repeated elements

`slices.Compact` and `slices.CompactFunc` move elements down in the same loop in which they read them. Vergo cannot read this code when your program calls it, so it uses [shorter code](../internal/core/slice_sources.go) that copies the list first, and assumes that both give the same result. Two targets support this. `slices-compact-func` is about Go's code and `slices-compact-func-short` is about the shorter code. Both follow the same rule, which leaves one possible result, so the two return the same elements.

Go's code is [compact.go](slices/compact/compact.go), after three edits:

- the function works on a copy of its argument, and gets the comparison as a table
- the second name for a part of the list, `s2`, is gone: `s2[i]` is written as `s[from+i]`, which is the same place in memory
- `clear` is a loop

[compact_test.go](slices/compact/compact_test.go) has every edit, with the reason why the result stays the same. Lean does not check these reasons. The test makes the file again from the installed Go release and fails if a character differs. It also compares both functions with Go on 200,000 lists. `TestCompactShort` checks that the shorter code is the one that Vergo uses.

**Other types and `Compact`.** The proof is about `uint32` numbers, but the comparison is a table with any answers. Take any list and any comparison. Give each element its position as a number, and put the answers of the comparison into the table. The code only moves elements and compares them, so it makes the same moves. As the table can hold any answers, this covers comparisons that are not transitive, and floats, where NaN is not equal to itself. `Compact` is the same code with `==` as the comparison, which the test checks. This argument is ours, and Lean does not check it. The table must fit in a list, so it covers lists of up to 3 billion elements on a 64-bit processor, and up to 46,340 on a 32-bit one.

What is not covered:

- a comparison that panics, that changes the list or anything else, or that gives different answers for the same two elements
- what is left in the list behind the result. Go sets those elements to zero. Vergo refuses code that reads them later
- whether an empty result is nil

## Inserting into a slice

`slices.Insert(s, i, v...)` works in place if the array behind `s` has room. The new elements can be in the same array, as in `slices.Insert(s, 1, s[2:4]...)`, even in a place that `Insert` overwrites on the way. Go's code compares addresses to find this case, and then uses three reversals. Vergo knows the elements of a slice, but not where they are or how much room is behind them.

So the target `slices-insert` is about [a copy](slices/insert/insert.go) in which the memory is a list. A slice is a part of this list, with a place, a length and a capacity. Every `s[i:]`, `copy` and `append` of Go's source becomes a call of a small function that does the same with these parts. [memory.go](slices/insert/memory.go) has these functions and says why the result stays the same. The branches, the comparison of the places, and the order of the steps are Go's own.

The proof covers slices that share memory in any way, and slices that share none. It says two things:

- The result has the elements of `s` before `i`, those of `v`, and the rest of `s`, as they were before the call. `Insert` panics exactly if `i` is negative or larger than the length of `s`.
- Nothing else in the memory changes: neither what is before `i` nor what is behind the last element of the result.

[A test](slices/insert/insert_test.go) makes the copy again from the installed Go release and fails if a character differs. It also compares the result and the memory with Go's `slices.Insert`, for every way to put two short slices into one array. That each change keeps the result is our argument. Lean does not check it.

When a rule of yours calls `slices.Insert`, Vergo puts [shorter code](../internal/core/slice_sources.go) in its place. The target `slices-insert-short` is about that code. Its proof gives the same elements and the same panics, so the two proofs together say that the shorter code is right.

The proofs do not cover

- the capacity of the result, or whether an empty result is nil
- running out of memory
- slices whose lengths together do not fit an `int`

The proofs are about elements of type `uint64`. The code only moves elements and never looks at them, so it does the same for every type. This too is our argument.

## SHA-256

When your code makes a checksum with `crypto/sha256`, Vergo [assumes](../docs/modules.md) only that the same bytes have the same checksum. The target `sha256-sums` proves more about Go's own Go code. [Its rule](crypto/sha256/Sums.lean) writes down SHA-256 as the standard [FIPS 180-4](https://csrc.nist.gov/pubs/fips/180-4/upd1/final) defines it, and says that the code returns exactly that.

The code in the proof writes any number of pieces, of any lengths, to one hash, and asks for the checksum after each piece. Every one of these checksums is that of the bytes written so far.

The proof is about [digest.go](crypto/sha256/digest.go), which is Go's source after a few edits:

- the bytes that wait for a full block are in a text, where Go's source has an array and a count
- the padding and the result are slices that grow, where Go's source fills arrays
- the call that notes the use of an approved algorithm is left out

[sha256_test.go](crypto/sha256/sha256_test.go) has every edit, with the reason why the result stays the same. Lean does not check these reasons. The test makes the file again from the installed Go release and fails if a character differs. It also compares the checksums with `crypto/sha256`, for messages in thousands of divisions and up to several hundred thousand bytes.

The proof does not cover

- **the assembly** that Go runs on amd64, arm64 and most other processors, often with special instructions for SHA-256. It replaces the function that works on the blocks. We assume that it gives the same answers
- the steps from `sha256.Sum256` and `sha256.New` to this code. They are short, but can also hand the work to BoringCrypto if a program was built for that
- saving and restoring the state of a hash, SHA-224 and other hash functions
- whether two messages can have the same checksum. No proof can rule that out

The standard defines no checksum for messages of 2<sup>61</sup> bytes or more. For these, the rule says what Go does: it keeps the lowest 64 bits of the length.

## Functions written in assembly

A proof is about Go code. On most processors Go computes `math.Floor`, `math.Ceil` and `math.Trunc` in assembly instead, or with a single instruction, which Vergo cannot read. The Go code runs on processors for which there is no assembly. That is why these three targets name `linux/mips64le`, which has a 64-bit `uint`, and `linux/arm`, which has a 32-bit one.

When a rule of yours calls one of them, Vergo puts [a short definition](../docs/history/milestones/milestone-108.md#rounding) in its place. The proofs show two things: Go's code returns exactly what the definition says, and that is the whole number that Go's documentation describes. One assumption is left: that the assembly gives the same answers. `TestWholeNumbersMatchAssembly` compares the two on thousands of numbers.

The three `math` proofs also assume that a processor [rounds the result of `+` and `-`](../docs/history/milestones/milestone-72.md) in the standard way.

The searches in strings are similar. When your code searches a string, Vergo [trusts short definitions](../docs/history/milestones/milestone-60.md) of what `strings.Index`, `IndexByteString` and `CountString` return. These proofs show that Go's own Go code returns exactly that. Each rule imports the trusted definition itself, so the two cannot drift apart.

- **`bytealg-count`** covers the Go code that runs on WebAssembly, 32-bit x86 and a few others. For other processors, such as amd64 and arm64, we assume that the assembly gives the same answers.
- **`bytealg-index-byte`** covers the Go code that runs on Plan 9 for amd64. All other common platforms use assembly, and we assume that it gives the same answers.
- **`strings-index`** covers processors for which Go has no assembly to search for a longer text, such as riscv64 and 32-bit x86 and Arm. The code there finds single bytes with `IndexByteString`, which is assembly, so the proof assumes that this returns the first position. On amd64, arm64, loong64, ppc64 and s390x, `strings.Index` takes a different path through the same function and also calls assembly for longer texts. The proof does not cover that path.

`strings.Compare` calls assembly on every processor that Go supports today. Go's source also has a plain Go version, for processors that have no assembly yet. **`strings-compare`** proves that this version returns exactly what Vergo [trusts](../docs/history/milestones/milestone-127.md). It says what the assembly is meant to do, but it is no proof about code that runs on your computer. [compare.go](internal/bytealg/compare/compare.go) has the version without any change except that it is all in one package. A test there makes the file again from the installed Go release, and compares it with `strings.Compare` on about 700,000 pairs of texts.

## What has no proof

Vergo makes these assumptions about Go's library too. They have no proof, and tests compare some of them with Go.

- **Package `context`** behaves as documented. Its code is plain Go, but it works with goroutines, channels, timers and locks, which Vergo has no model of. For a context without a deadline, a proof of the steps under the lock is thinkable, but not of the order in which other goroutines run them.
- **A time zone** gives the same answer for the same moment, without a panic. The search in its table is plain Go. It only reads, and Go does not change a zone after it has loaded it, so the same question has the same answer. That the search does not panic needs two more facts, which could be proved one day: loading refuses a file whose table points to a missing zone, and the code for the rule at the end of a file, such as `CET-1CEST,M3.5.0,M10.5.0/3`, handles every text.
- **`binary.Read` for a struct** sets the fields in order. It finds the fields with package `reflect` while the program runs, which Vergo cannot read. Numbers do not need this assumption.
- **`maps.Clone`, `os.Getenv` and package `log`** depend on Go's runtime or on the system.

## Add a proof

1. Put the rule and the proof in the directory of the package, such as `stdlib/net/netip/`.
2. Add a target to `vergo.yaml`. For a function that has no Go code on common processors, add `platforms` to the target.
3. Add a row to the table above. A test requires it.
4. Run `vergo verify NAME` here with both Go releases.

A new Go release can change a function. If its proof then fails, compare the source of the two releases first. The rule should stay as it is, because Go promises the same behavior.


## Replay sorting and ordered proofs

Named specifications for the ordered profile are `less`, `compare`, `sorted`, `lex`, `add64` and `binary`. From the repository root:

```sh
go build -o ./vergo ./cmd/vergo
./vergo check -profile ordered -spec less -pkg cmp -func Less -proof stdlib/cmp/Less.proof
./vergo check -profile ordered -spec compare -pkg cmp -func Compare -proof stdlib/cmp/Compare.proof
./vergo check -profile ordered -spec sorted -pkg slices -func IsSorted -proof stdlib/slices/IsSorted.proof -helper-proof stdlib/cmp/Less.proof
./vergo check -profile ordered -spec lex -pkg slices -func Compare -proof stdlib/slices/Compare.proof -helper-proof stdlib/cmp/Compare.proof
./vergo check -profile ordered -spec add64 -pkg math/bits -func Add64 -proof stdlib/math/bits/Add64.proof
./vergo check -profile ordered -spec binary -pkg slices -func BinarySearch -proof stdlib/slices/BinarySearch.proof -helper-proof stdlib/cmp/Less.proof
```

Replay public Sort and its helpers on both widths:

```sh
go build -o /tmp/vergo ./cmd/vergo
p=stdlib/slices
less=less=stdlib/cmp/Less.proof
for arch in 386 amd64; do
  replay() { GOOS=linux GOARCH=$arch /tmp/vergo check -pkg slices "$@"; }
  replay -profile mutable -spec sift-down -func siftDownOrdered \
    -proof "$p/SiftDown.proof" -helper-proof "$less"
  replay -profile mutable -spec heap-sort -func heapSortOrdered \
    -proof "$p/HeapSort.proof" -helper-proof "sift-down=$p/SiftDown.proof" -helper-proof "$less"
  replay -profile ordered -spec choose-pivot -func choosePivotOrdered \
    -proof "$p/ChoosePivot.proof" -helper-proof "$less"
  replay -profile mutable -spec break-patterns -func breakPatternsOrdered \
    -proof "$p/BreakPatterns.proof"
  set -- -helper-proof "$less" \
    -helper-proof "insertion=$p/InsertionSort.proof" \
    -helper-proof "heap-sort=$p/HeapSort.proof" -helper-proof "sift-down=$p/SiftDown.proof" \
    -helper-proof "break-patterns=$p/BreakPatterns.proof" -helper-proof "choose-pivot=$p/ChoosePivot.proof" \
    -helper-proof "reverse-range=$p/ReverseRange.proof" -helper-proof "partial-insertion=$p/PartialInsertion.proof" \
    -helper-proof "partition-equal=$p/PartitionEqual.proof" -helper-proof "partition=$p/Partition.proof"
  replay -profile mutable -spec pdqsort -func pdqsortOrdered -proof "$p/PdqSort.proof" "$@"
  replay -profile mutable -spec sort -func Sort -proof "$p/Sort.proof" \
    -helper-proof "pdqsort=$p/PdqSort.proof" "$@"
done
```
