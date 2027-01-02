# Verify code in your Go module

You need Go 1.26 or newer. Contributors pin the releases in [testing and CI](testing-and-ci.md#supported-go-releases). Run `go install github.com/nickethier/vergo/cmd/vergo@latest` and add the Go bin directory to PATH. Then run [`vergo setup`](setup.md) to install Lean 4.22.0 (new in v0.2.0), or put your own Lean 4.22.0 on PATH. With elan, use `elan toolchain install leanprover/lean4:v4.22.0`. `vergo version` shows what you installed and the Go release that built it. The consuming Go module needs no Vergo dependency. For a working example, run `vergo verify` from [testdata/module](../testdata/module).

## First property

Run these commands in the consuming module. Paths and package patterns are relative to the nearest go.mod, even when invoked in a subdirectory.

In a [Go workspace](https://go.dev/ref/mod#workspaces), `scan`, `rules`, `try`, `doctor` and `verify ./...` also work beside the modules, for example in the directory of `go.work`. There `./...` covers every module of the workspace, and paths are relative to `go.work`. The other commands work on one module, so run them inside it. Loading packages never changes `go.work.sum`, but `try` and `verify` also build your tests, which can add checksums to it as `go test` does.

```sh
vergo doctor
vergo scan --all ./...
vergo explain .:Quota.Take
vergo init
vergo add .:Quota.Take --name take
vergo explain take
vergo verify take
```

Build Vergo with the same Go release as the module or a newer one. An older build can fail to load newer standard library sources. `vergo doctor` shows the release Vergo was built with and prints a rebuild command when it is too old. In JSON, look for `vergo_go_version` and `warning`.

You can also write rules as ordinary Go functions and list them with `vergo rules`, look for inputs that break them with `vergo try`, and prove them with `vergo verify ./...`. See [Go rules](rules.md).

Substitute a selector from scan. Scan works without Lean. With `--all` it lists candidates for the default profile alongside the first known blocker. Without `--all` it [suggests a few Go rules](rules.md#find-a-place-to-start) and summarizes the rest. `--json` always reports every function and leaves the suggestions out. Scan lists functions in generated files as `skipped` without checking them, unless you add `--generated` or name one. A candidate cleared extraction and rendering for this build. It has no proof yet. Use `vergo emit -pkg . -func Quota.Take -profile auto` at the module root to see the complete model. For a group use `vergo add . --machine Quota.Take,Quota.Reset --name events`.

To check a particular specialization, run `vergo scan './pkg:Identity[uint16]'` and `vergo explain './pkg:Identity[uint16]'`. Both commands show the concrete selector and its provenance. For a method, name the type arguments of its receiver, as in `Set[string].Has`. For a bare generic name, scan picks type arguments that the constraints allow, `uint64` if possible. It has none for a constraint with methods. An explicit selector resolves types in the package. Follow the suggested command if a package shadows a built-in name.

In JSON, look for `concrete_selector` and `provenance` on each scan symbol or explain declaration. The optional `inlined_loop` and `inlined_storage` fields identify forwarded code recorded by the IR. The selected declaration remains the proof target. On failure, `failed_stage` identifies the first blocker on the package or symbol in scan and on the result in explain. A failed default leaves other instantiations untested.

Scan stops at the first blocker of each function. To see everything that stands in the way of one function, run `vergo scan --all-blockers ./pkg:Func`. [Go rules](rules.md#list-the-rules) explains how it finds the list and how to read it. In JSON, `blockers` has the list and `blockers_complete` says that Vergo can model the function without them.

For whole packages, `vergo scan --all-blockers ./...` adds a quick estimate to each blocked symbol and leaves the rest of the report unchanged. Each entry names the compiler change that would lift it (`fix`), and `via` when the blocker is in a function it calls. A `source` of `compiler` or `both` means that the compiler reported it. An entry with only `audit` comes from checking each part of the function on its own. The estimate can name things that do not matter and miss others, so a function can still be blocked after everything on it is fixed. [Real module coverage](module-coverage.md) uses it to rank blockers across popular Go modules.

The initial verification should fail. Replace the scaffold in `verify/take/Contract.lean` with the independently reviewed property. This example specifies rejection without mutation and the precise successful debit.

```lean
import Model

def Contract : Prop := ∀ (q : GoRecords.Quota) (n : BitVec 64),
  if n > q.f_Remaining then implementation q n = (q, false)
  else implementation q n = (⟨q.f_Remaining - n⟩, true)
```

The generated Lean uses your Go parameter names, so goals and errors read like the function. A trailing underscore marks a name that Lean already uses, such as `end_`. Blank parameters and built-in specifications keep the names Vergo chooses. Lean applies arguments by position, so renaming a Go parameter does not break a proof unless it names the argument, as in `implementation (n := 1)`.

Check input domains against explain. For example, a byte represented by Nat needs a premise `x < 256`. Check the output encoding too. Use `decide` to turn a decidable proposition into a Bool when appropriate. Freeze the contract before assigning proof work. Edit `verify/take/Proof.lean` and rerun `vergo verify take`.

```lean
import Contract

theorem proved : Contract := by
  intro q n
  unfold implementation
  split <;> simp_all
```

Use normal helper lemmas. `vergo verify take` shows the first error at its position in your file, with the goal Lean still needs. Add `--json` for the same facts in a form that tools can read. A failed tactic alone provides no counterexample. To share a contract, pass an existing module-relative file to `--contract` on the next add, leaving each target its own proof. Use `--proof` for an existing proof. Add refuses duplicate IDs and preserves edits.

To compare the compiled Go method with the generated Lean model on concrete inputs, run `vergo conform -target take`. The [native conformance guide](native-conformance.md) also covers independent specifications, bounded domains, stateful traces, replay and [exporting reviewed failures as Go tests](native-conformance.md#export-a-reviewed-counterexample).

A failed proof does not show that the code is wrong. A warning that the rule is always true means the pass says nothing about your code. For more complex proofs, [inspect the steps that need justification](contributor/obligations.md) alongside their Go source locations.

## Review changes against the same contract

For a refactor, rerun the existing proof first. If the proof depends on the old implementation, update it against the same contract. If the intended behavior changes, review the contract change explicitly. In the [quota experiment](history/milestones/milestone-5-results.md), changing `<` to `<=` broke both the method and machine proofs. Reversing the operands and the comparison together preserved both proofs.

## Read-only pointer methods

Select a declared method as `Type.Method`, including when Go declares it on `*Type`. For example, with the [bbolt benchmark](../research/m7/) checked out, run these commands from its module root.

```sh
vergo scan ./internal/common
vergo explain page-valid
vergo verify page-valid
```

The model takes a snapshot of the record. **The caller must provide a non-nil receiver and keep its contents stable throughout the call.** The proof does not cover nil dereferences or concurrent changes. Review this assumption at call sites. Vergo shows it in the generated scaffold and verification report. The JSON report records `read_only_receiver` on the interface and the corresponding rule in `model_assumptions`. Changing from a pointer method to a value method invalidates evidence even when the field projections look identical.

The method can take arguments, loop, return any results that a [value function](modules.md) can return, and call other functions. Its struct must be named, and [fields without a model](#fields-without-a-model) must stay unused. It may call other read-only methods on its own receiver. The analyzer follows those calls even when the return value is discarded.

Vergo rejects a method that lets its receiver out of sight: passing it to another function, capturing it in a closure or converting it to an interface. A method that returns its receiver, or passes it or another pointer on to be read, can still have the model for [pointers that may be nil](#pointers-that-may-be-nil). A method outside this subset can still be used by the application. Its behavior is outside the proof.

A method with a loop takes a `fuel` argument in Lean, one unit for each visit to a loop header, and its result is a `Step`. The contract states how much fuel is enough, as in [Set.Sum](../testdata/conformance/m48_methods/verify/Sum.lean).

A Go `uint16` field, including a named type with that representation, uses Lean `BitVec 16`. Equality and inequality preserve the entire 0 through 65535 range. The initial support excludes ordering, conversions, arithmetic and masks at that width.

## Fields without a model

A struct often holds something Vergo cannot model, such as a pointer, a channel or a callback. You can still prove a method on it, as long as neither the method nor anything it calls uses such a field. This works for value and pointer receivers, and for structs nested by value. It also works in a function or a [Go rule](rules.md), for each struct that it takes by value or keeps in a variable.

A map in a field is skipped too, unless the code reads it. Then it gets [a model](#maps-from-the-caller) if its keys and elements allow it.

The skipped fields are absent from the generated Lean structure. `vergo scan`, `vergo explain`, the contract scaffold and the verification report list them under `skipped_fields` with their Go types. Read that list before relying on a proof: it says nothing about what those fields hold. A contract such as `{ h with f_count := h.f_count + 1 }` covers the modeled fields only.

A struct with skipped fields can be an input, a result, a loop variable or a value in another struct, and code can copy it as a whole. Nothing that your code decides may depend on a skipped field, so Vergo rejects code that reads one, and code that compares or converts a whole struct that has one.

Code can set a skipped field to any value that Vergo can follow otherwise, and to a context, a logger, a function, a channel or a pointer that the code only passes on. So [a constructor](#constructors) can take all of these, replace a nil logger by a default one, and end with `return &Cache{max: max, log: log, onEvict: f, items: map[string]int64{}}`. Vergo also accepts lists and maps of structs with skipped fields, and functional options such as `WithLogger(log)`:

```go
type Entry struct {
	Key  string
	Val  int
	Meta any // Set and copied, but never read.
}

func (c *Cache) Put(e Entry) error {
	if len(c.byKey) >= c.max {
		return ErrFull
	}
	c.byKey[e.Key] = e
	return nil
}
```

In a rule, pass `nil` for a pointer such as `*slog.Logger`, as in `NewCache(nil, max)`, or a new struct such as `&http.Client{}`. For an interface, pass `nil` or a small type of your own. These still have no model:

- `*p = e` through a pointer, `copy` and arrays, for structs with skipped fields.
- A call of a function that a local struct holds in a field, if the code changes the struct after it makes it. Vergo [follows other structs with functions](#pass-a-function), such as `Option{apply: f}`.
- An option that keeps a function, as in `WithHook(f)`.

`time.Time` is the most common struct of this kind. Its model has everything except the location, so Vergo can follow `Before`, `After`, `Compare`, `Equal`, `Sub`, `Add`, `IsZero`, `UTC`, `Local` and `time.Unix`. Outside a rule, it rejects `==` on two times, because that compares their locations, and methods such as `Year`, which read it. [Rules about times](rules.md#rules-about-times) can use both. `Format` and `time.Parse` have no model. [Milestone 102](history/milestones/milestone-102.md) has examples.

A proof about sorted input times may need the assumption `time_order`. If a is not after b and b is not after c, Vergo then assumes that a is not after c. The report warns when the proof depends on this. Go can break this order when only some times have a monotonic reading, even if the clock never goes backwards. See [input times](history/milestones/milestone-136.md#input-times).

The message names the field or the struct. Adding, removing or retyping a skipped field makes existing evidence stale. [Milestone 46](history/milestones/milestone-46.md) explains why this is sound, and [Milestone 51](history/milestones/milestone-51.md) and [Milestone 61](history/milestones/milestone-61.md) extend it to functions and constructors. [Milestone 102](history/milestones/milestone-102.md) extends it to results, and [Milestone 115](history/milestones/milestone-115.md) to what code can store.

## Generic functions and types

Vergo models a generic function once for each set of type arguments. Your code sets them where it calls the function, so there is nothing to write down:

```go
type Set[T comparable] struct{ m map[T]struct{} }

func (s Set[T]) Has(v T) bool { _, ok := s.m[v]; return ok }

func CanOpen(owner, role string, roles []string, blocked Set[string]) bool {
	return !blocked.Has(owner) && slices.Contains(roles, role)
}
```

A type argument can be a string, a named type, a struct or another generic type. That covers `slices.Contains`, `slices.Index`, `slices.Equal`, `slices.Max`, `min`, `max` and helpers of your own, also with a function as an argument, such as `Filter(users, func(u User) bool { ... })`.

A rule in Go takes the type arguments you give it, as in `func RuleUndo(h History[string], v string) bool`. A rule itself cannot be generic. For Lean, select one instance: `vergo add './pkg:Set[string].Has' --name has`.

A proof covers the type arguments of that model and no others.

These have no model:

- A type declared inside a generic function.
- Functions that change the elements of a slice of strings or structs, unless they only [sort, reverse or compact it](#sort-a-slice). `slices.Concat` has no model for these types either.
- A generic type that refers to itself, if the function reads that field.

[Milestone 101](history/milestones/milestone-101.md) has examples and proofs.

## Strings, arrays and slices in a struct

A method can use fields that are strings, or arrays and slices of integers. In Lean a string is a list of bytes, an array is a `Vector` and a slice is a list of its elements. Indexing out of range gives `.panic`, so the result type becomes a `Vergo.Outcome`.

- A slice is a copy of its elements. The caller must keep them unchanged during the call, and nil and empty are the same unless the code [compares with nil](#nil-and-empty). Reports state this under `slice_fields`.
- A method can replace a slice field and write an element of an array or a slice, as in `s.words[i>>6] |= bit` or `c.Items[i].Qty = n` ([Milestone 95](history/milestones/milestone-95.md)). The report then says that no other slice may use the same memory. In your own code, Vergo checks this for each caller that it models.
- A slice may share memory with an array in the same struct, as after `b.data = b.small[:]`. Vergo therefore rejects a pointer method that writes an array when the struct or an argument also has a slice of that element type.
- If a writing method panics, the model does not describe the fields it had already written. Reports state this under `receiver_panic`.

[Milestone 47](history/milestones/milestone-47.md) has examples and proofs.

## Writable pointer methods

For a method such as bbolt’s `InBucket.IncSequence()`, the Go return list is empty. The generated model instead returns the final receiver. Write the property against the whole record so a second store to the root field can break the proof.

```lean
import Model

def Contract : Prop :=
  ∀ (h : GoRecords.«InBucket»),
    implementation h = { h with f_sequence := h.f_sequence + 1 }
```

Here the sequence is a 64-bit word. Incrementing its maximum gives zero. The update syntax also requires every other field to retain its old value.

**The caller must provide a non-nil receiver with exclusive access throughout the call.** Vergo records this domain under `writable_receiver`. Check the caller separately. The model cannot establish exclusivity, mapped-memory safety or the effects of a transaction.

The arguments and results can be scalars, strings, arrays, slices or named records, and a result can also be an [error](#error-results). In Lean the Go results come first, in order, and the final receiver comes last. Fields that are not scalars, [strings, arrays, slices](#strings-arrays-and-slices-in-a-struct) or named records of them are [skipped](#fields-without-a-model), and the method must not use them.

The method can [branch](history/milestones/milestone-12.md), loop, and call value functions and other methods on its own receiver, including ones that write. Each call gets the receiver as it is at that point, and the state that a writing method leaves is what the next statement sees. A write must resolve to a receiver field. Loads observe the latest preceding store. Values already loaded retain their earlier contents.

A loop in a writing method can only call functions that cannot panic. In a read-only method or an ordinary function, a loop [can call functions that panic](history/milestones/milestone-62.md). A function on values [can call several functions with loops](history/milestones/milestone-70.md), also from its own loop. A writing method cannot call a function that loops, or [call itself](#functions-that-call-themselves). `defer`, `go`, escaping addresses, pointer comparisons and writes through other pointers are outside this subset. Run `vergo scan` to check a particular method. [Milestone 48](history/milestones/milestone-48.md) has examples and proofs.

A setter can replace a whole field with a record argument of the same named type. For example, bbolt’s `Meta.SetRootBucket(b InBucket)` stores a complete bucket header. The following property preserves every other field, including the freelist and checksum.

```lean
def Contract : Prop :=
  ∀ (h : GoRecords.Meta) (v : GoRecords.InBucket),
    implementation h v = { h with f_root := v }
```

Methods may [read and update nested fields](history/milestones/milestone-31.md), including fields promoted through embedded value records. Local copies preserve the original values. Intermediate field addresses must stay within the method and resolve directly to the receiver. Access through embedded pointers and escaped addresses remain unsupported. The exceptions are a field that holds [a struct with pointer methods](#pointer-methods-on-a-struct-in-a-field), and [an element of a slice](#pointer-methods-on-an-element-of-a-slice).

## Pointer methods on a local struct

A function can also keep a struct in its own variable, or take one by value, and call pointer methods on it. This is how a [Go rule](rules.md) checks a method that changes its receiver:

```go
func RuleTakeNeverNegative(balance, n int64) bool {
	a := Account{balance: balance}
	a.Take(n)
	return balance < 0 || a.balance >= 0
}
```

Each call takes the current value and gives back the new one, so the statements after it see the change. The contract needs no assumption about exclusive access, because Vergo checks that the address stays inside the function. A pointer such as `a := &Account{}` or `b := &a` works in the same way.

- The struct can have [fields without a model](#fields-without-a-model) that the code does not use.
- The address can only be used to read or write fields, to copy the struct, to call its methods and to [lend it to a function](#lending-a-struct-to-a-function). Vergo rejects storing it or capturing it. A function can [return it](#constructors).
- A loop can change the struct and call its methods, as in `for i := range len(s) { t.Mark(s[i]) }`. A panic in such a method ends the loop and the function. A method with a loop of its own can be called too, if no field of the struct is an array. [Milestone 80](history/milestones/milestone-80.md) has examples and proofs.
- Vergo rejects one expression that reads a field and calls a method that changes it, as in `a.balance + a.Withdraw(n)`, because Go does not fix the order. Use two statements.

[Milestone 49](history/milestones/milestone-49.md) has examples and proofs.

## Lending a struct to a function

A function can pass the address of its own struct as the first argument of another function, which may change the struct:

```go
c := Cursor{Data: data}
if !Skip(&c, 2) {
	return 0, false
}
```

The parameter can also be an interface with methods, as in `readNumber(bytes.NewReader(data))` with `func readNumber(r io.ByteReader) (uint64, error)`. Vergo knows the type of the struct there, so it follows each method call to its Go source. It also knows the answer of a type assertion or a type switch on `r`, as in `br, ok := r.(io.ByteReader)`, and leaves out the branches that Go never takes.

- The called function has to follow the same rules as a method. It cannot store the pointer, compare it with another one or take the type out of the interface.
- The pointer can be any argument if the called function is in the same module and the code around it only has the struct in a variable. In Go's own library it has to be the first one.

`vergo scan` also accepts a function with such a pointer parameter itself, unless the function compares the pointer with nil. The proof then holds for a pointer that is not nil, and the report says so. [Milestone 83](history/milestones/milestone-83.md) has examples and proofs.

## Pointer methods on a struct in a field

A struct can hold another struct whose pointer methods change it:

```go
type Decoder struct {
	in    bytes.Reader
	count int
}

func (d *Decoder) Next() (byte, error) {
	d.count++
	return d.in.ReadByte()
}
```

The field can be at any depth, such as `f.decoder.in`, or embedded. The outer struct can be a receiver, a pointer parameter or a local variable. A function can also get the address of the field, as in `skip(&d.in, 2)`, in any parameter whose type is a pointer to that struct. Go panics if the outer pointer is nil, and so does the model.

- The field holds the struct itself, or [a pointer that nothing else has](#readers-in-a-field).
- A call cannot get two pointers into the same outer struct, as in `b.first.CopyFrom(&b.second)`.
- The called function cannot store the pointer or set it to something else. The caller cannot keep it in a variable first, as in `c := &d.in`.
- The methods of the types in `sync` are not followed this way. A `strings.Builder` has to be [a local variable](#build-a-text), not a field. Neither is a deferred call.

[Milestone 97](history/milestones/milestone-97.md) has examples and proofs.

### Readers in a field

Decoders often keep a pointer or an interface:

```go
type Decoder struct {
	in  io.ByteReader
	Err error
}

func NewDecoder(r io.ByteReader) *Decoder { return &Decoder{in: r} }

func Pair(data []byte) (uint16, error) {
	d := NewDecoder(bytes.NewReader(data))
	hi := d.Byte()
	lo := d.Byte()
	return uint16(hi)<<8 | uint16(lo), d.Err
}
```

Vergo accepts `Pair` if it can show that nothing else has the pointer in the field. It then models the field as if it held the struct itself. The field can also have a type such as `*bytes.Reader` or a pointer to your own struct, as in a parser with a lexer.

- The pointer has to come from a new struct, such as `bytes.NewReader(data)`. Vergo rejects a function that copies the decoder or gives one reader to two decoders.
- One function cannot use decoders with readers of two types, such as `*bytes.Reader` and `*strings.Reader`. Two functions can.
- `Decoder.Byte` on its own has no known reader. Write the rule about a function that makes the decoder, such as `Pair`.

`io.ReadAll` works with a `bytes.Reader` or a `strings.Reader`. Vergo does not translate it. It assumes that `io.ReadAll` returns all bytes that the reader has left and no error, and the report says so. [A proof about Go's code](../stdlib/README.md#reading-everything) supports this.

[Milestone 119](history/milestones/milestone-119.md) has examples and proofs.

## Parsers of binary messages

A parser changes things that belong to its caller: the position of a reader, a buffer, or the error that a cursor keeps. Vergo follows such changes through calls:

```go
func readSize(r io.Reader) (uint32, error) {
	var b [4]byte
	if _, err := io.ReadFull(r, b[:]); err != nil {
		return 0, fmt.Errorf("size: %w", err)
	}
	return binary.BigEndian.Uint32(b[:]), nil
}
```

| Code | Support |
|---|---|
| `r.Read(buf)`, `io.ReadFull(r, buf)` | Yes, for a reader of bytes in memory |
| `io.LimitReader(r, n)`, also with `io.ReadAll` | Yes, for such a reader |
| `binary.Read(r, order, &x)` | Yes, if `x` is a number, a Boolean, or a struct of them. Not for a slice |
| `r.(io.ByteReader)` | Yes, if Vergo knows the type of the reader |
| A helper that writes to its slice argument, `copy`, `binary.BigEndian.PutUint16(b[2:], n)` | Yes, if the function that calls it made the slice, or if a rule got the slice as an input |
| A method that appends to a slice in its struct | Yes |
| `binary.Write`, `bufio.Reader` | No |

When helpers share a `*bytes.Reader`, check the remaining length as well as the decoded value. For example, after a tag byte and a two-byte big-endian field, a four-byte message should have one byte left. A short field can consume the rest of the message even when `binary.Read` leaves its destination unchanged. In contrast, `io.ReadFull` writes the available prefix into the destination on a short read.

A reader of bytes in memory is a `*bytes.Reader`, a `*strings.Reader`, an `*io.LimitedReader` of one, or a struct of yours whose `Read` method only calls one of these.

- The rule has to call a function that takes the bytes, such as `Parse(data []byte)`. Vergo does not know the reader of `readSize` on its own.
- Each buffer that a call changes needs one name at a time. Vergo rejects a call that fills a buffer while another slice still uses its memory. A call such as `both(&c, &c)`, which gets one struct twice, works for some functions.
- A rule can pass its own input as the buffer, as in `PutShelf(shelf, buf, off)`. That needs a type for the buffer that no other input can share memory with: Vergo rejects a rule that writes to one of two `[]byte` inputs, or to a `[]byte` beside an input of type `any`.
- `io.ReadAll` with a limit and `binary.Read` for a struct are assumptions that reports name.
- Vergo accepts functions with many reads one after the other, but often cannot prove a rule about them in time. Write rules about the parts first.

[Milestone 126](history/milestones/milestone-126.md) has examples and proofs.

## Pointer methods on an element of a slice

A struct can hold a slice of other structs whose pointer methods change them:

```go
type Bank struct {
	accounts []Account
	refused  int
}

func (b *Bank) Withdraw(i, n int) bool {
	if !b.accounts[i].Take(n) {
		b.refused++
		return false
	}
	return true
}
```

The slice can be a field at any depth of a struct, as above, or a local variable that holds a slice made in the function. A function can also get the address of the element, as in `charge(&b.accounts[i], 2)`, and the method can belong to a field of the element, as in `b.accounts[i].limits.Raise()`. Go panics if the index is out of range, and so does the model, even if the method never uses its receiver.

- The index can be a variable, a field or arithmetic. An index that calls a function, as in `b.accounts[b.find(id)].Add(n)`, needs a variable first.
- The call cannot get anything else that leads to the slice: the struct that holds it, a pointer to another element, a function or an interface.
- An argument cannot call a function that could replace the slice, as in `b.accounts[i].Add(b.grow())`, because Go does not order the two. Put the call in a statement of its own. A call such as `b.accounts[j].Draw(n)` is fine, because it only changes elements.
- The caller can keep the pointer in a variable, as in `a := &b.accounts[i]`, and call methods on `a`. While it uses `a`, nothing may give `b.accounts` another slice, also not a method that it calls. The call cannot be deferred.
- A method cannot change an element of a slice that the function got as an argument. A method that only reads it can be called.
- After the call, another slice that may share the memory cannot be read.
- Elements that are pointers, slices in elements of slices, and arrays are not followed this way.

[Milestone 103](history/milestones/milestone-103.md) has examples and proofs.

## Lists that the code changes in place

Code can append to a list that is inside of an element of another list:

```go
type Entry struct {
	Customer string
	Amounts  []int
}

type Ledger struct{ entries []Entry }

func (l *Ledger) Owe(customer string, amount int) {
	for i := range l.entries {
		if e := &l.entries[i]; e.Customer == customer {
			e.Amounts = append(e.Amounts, amount)
			return
		}
	}
	l.entries = append(l.entries, Entry{Customer: customer, Amounts: []int{amount}})
}
```

It can also filter a list without new memory. The loop writes only elements that it has read:

```go
open := l.entries[:0]
for _, e := range l.entries {
	if len(e.Amounts) != 0 {
		open = append(open, e)
	}
}
l.entries = open
```

These work too: a write to a list that a function made, as in `parts := strings.Split(s, "."); parts[0] = "x"`, a local array as a buffer, as in `var buf [64]byte` with `append(buf[:0], s...)`, the bytes of a text, as in `b := []byte(s); b[i] = '-'`, and an array of counters that a loop changes.

`copy` can fill a new slice, also from a string and in several steps:

```go
out := make([]byte, len(section)+len(key))
copy(out[copy(out, section):], key)
```

The copies have to fill it completely and in order ([Milestone 140](history/milestones/milestone-140-results.md)).

Two lists can share memory in Go, and then a change to one shows in the other. A model has only the elements, so Vergo checks that no such change is visible. It rejects the function otherwise:

- `append to a slice that something else may reach`: two elements or variables may have the same list. Copy it first with `slices.Clone`.
- `append to a slice in an element of a list, whose result does not go back into the list`: assign the result to the same field.
- `use of elements that an earlier append or store may have overwritten`: the code reads a list after a filter wrote over it. Read the result of the filter, or filter into a new list.

Vergo does not follow writes to an element of an inner list, as in `rows[i].vals[j] = x` or `grid[i][j] = x`, or through a list of pointers.

[Milestone 124](history/milestones/milestone-124.md) has examples and proofs.

## Constructors

A function can return a pointer to a struct that it made, and its callers can use the result like a struct of their own:

```go
func NewAccount(balance int64) *Account {
	return &Account{balance: max(balance, 0)}
}

func RuleNewAccountInCredit(balance, n int64) bool {
	a := NewAccount(balance)
	a.Take(n)
	return a.balance >= 0
}
```

The model of `NewAccount` returns the struct, not an address. A contract can therefore compare the result with a struct value. Vergo checks that nothing else holds the address when the function returns, and that the pointer is not nil.

A constructor with an error result can return nil beside a non-nil error. Its callers must look at the error before they use the pointer:

```go
func RuleOpenInCredit(balance, n int64) bool {
	a, err := Open(balance)
	if err != nil {
		return true
	}
	a.Take(n)
	return a.balance >= 0
}
```

The model returns a zero struct for the nil, so a contract should say what the struct is only when there is no error.

- Every `return` must name a struct made in the function, or the result of another constructor, or nil beside an error that cannot be nil there. The error must be the last result. A function that returns one of its inputs, a variable that can hold different structs, or nil without an error can still have the model for [pointers that may be nil](#pointers-that-may-be-nil).
- The function can return several structs, and other results beside them. It cannot return one struct twice.
- A constructor that is called in a function with a loop cannot loop or panic itself. The function must look at the error before the loop. Neither can take pointers.
- A method with a pointer receiver cannot be a constructor.
- The struct can have [fields without a model](#fields-without-a-model). The limits for [a local struct](#pointer-methods-on-a-local-struct) apply too.

[Milestone 57](history/milestones/milestone-57.md) and [Milestone 59](history/milestones/milestone-59.md) have examples and proofs.

## Chained calls

A method with a pointer receiver can return that receiver, so that calls can be chained:

```go
func (q *Query) Limit(n int64) *Query {
	q.limit = n
	return q
}

func RuleLimit(n int64) bool { return New().Limit(n).Name("all").limit == n }
```

The model of `Limit` gives the final contents of the receiver, as it does for a method that returns nothing. The method must change its receiver and return it on every path, with no other result. [Milestone 69](history/milestones/milestone-69.md) has examples and proofs.

Calls can also pass on the pointer to a struct that a function just made, and get other such pointers:

```go
req := NewMessage(7)
resp := new(Message).ReplyTo(req).Note("late")
```

Both names of one struct then see each change. Every step has to return the same pointer on all paths: its receiver, one parameter, or a struct that it made. Vergo rejects a step that returns its receiver on one path and nil or another struct on the next, and two structs that extend one list. [Milestone 138](history/milestones/milestone-138.md) has examples and proofs.

## Pointers that may be nil

A function or a [Go rule](rules.md) can read structs, numbers, Booleans and strings through pointers, also through pointer fields:

```go
func (l *Limit) GetMax() int64 {
	if l != nil {
		return l.Max
	}
	return 0
}

func Max(c *Config) int64 { return c.GetLimit().GetMax() }
```

In Lean, such a pointer has two fields. `f_NonNil` says whether it is non-nil, and `f_Value` is what it points to. `f_Value` means nothing when `f_NonNil` is false, so state the nil case separately. Following a nil pointer is a panic.

- The function and everything that it calls must change nothing that a pointer can reach. It can fill in a new struct or variable before it keeps a pointer to it.
- **The caller must keep all of that unchanged during the call.** Reports state this under `pointer_values`.
- Compare pointers only with nil. The model does not say whether two pointers are the same.
- The function can return such a pointer, and can take slices of them.
- A pointer field that leads back to its own struct type makes [a list or a tree](#lists-and-trees).

Vergo uses this model only when no other model of pointers fits. [Milestone 73](history/milestones/milestone-73.md) has examples and proofs for structs, and [Milestone 84](history/milestones/milestone-84.md) for optional numbers and strings:

```go
func (s *Settings) GetRetries() int64 {
	if s == nil || s.Retries == nil {
		return 3
	}
	return *s.Retries
}
```

Functions that make such pointers have a model too, such as `func Of(n int64) *int64 { return &n }` and generic helpers like `Or[T any](p *T, other T) T`. A pointer to a slice or to another pointer has none.

A loop can keep and return a struct or a pointer ([Milestone 85](history/milestones/milestone-85.md)), such as the user with an ID or the cheapest item. It can also keep the address of its loop variable, if the module has `go 1.22` or later, or of an element of a slice, if the function and what it calls write to no slice of that type.

### Lists and trees

A struct with a pointer to its own type is a node of a list or a tree:

```go
type Tree struct {
	Key         int
	Left, Right *Tree
}

func (t *Tree) Insert(key int) *Tree {
	switch {
	case t == nil:
		return &Tree{Key: key}
	case key < t.Key:
		return &Tree{t.Key, t.Left.Insert(key), t.Right}
	case key > t.Key:
		return &Tree{t.Key, t.Left, t.Right.Insert(key)}
	}
	return t
}
```

In Lean the pointer is a type with the cases `null` and `node`, so a proof can use induction. `nodes` counts the nodes, and `Valid` says that every number in them fits its Go type.

- **A list or tree from the caller must end.** No pointer in it may lead back to where it came from, and it must have fewer than 2^56 nodes, or 2^28 on a 32-bit target. A node counts once for each way to reach it. Reports state this under `linked_values`.
- Code can walk through nodes and make new ones. It cannot change a node that a pointer already leads to, as in `last.Next = &Node{}` in a loop.
- Besides its pointers a node can hold numbers, Booleans, strings and structs of those. Other fields, such as a slice of children, have [no model](#fields-without-a-model).

[Milestone 109](history/milestones/milestone-109.md) has examples and proofs.

### Functions that call themselves

A function that computes a value can call itself, on lists and trees as well as on numbers, strings and slices. In Lean it takes `fuel`, like a loop, and each call gets one less. A proof shows that some amount is enough, so the recursion ends. Reports state under `recursion` that the proof assumes enough call stack.

Such a function cannot have a loop of its own, write to a pointer or slice, or take a function. Two functions that call each other work only if each such call is the last thing that the function does.

## Interfaces and type switches

A function can take, return or store an interface, and look at the type of the value in it:

```go
func SettingInt(v any, fallback int64) int64 {
	switch x := v.(type) {
	case int64:
		return x
	case int:
		return int64(x)
	}
	return fallback
}

func RuleSettingIntKept(n, fallback int64) bool { return SettingInt(n, fallback) == n }
```

The same works for a struct field that holds one of several types, as protobuf generates for a `oneof`, and for a field such as `r io.Reader` that the function only stores or compares with nil.

A helper can call a known implementation with a request struct passed by value, even if some fields point to data. For example, `func use(s Service, r Request) uint8 { return s.Value(r) }` can forward a request with a `*uint8` field. The read-only pointer model preserves nil checks and reads through shared pointers. This case requires a known receiver on each path. A method that stores the request in a global or writes through the pointer cannot use this model.

In Lean the interface is a structure with a field `Kind` and a field for each type that the code mentions. `Kind` is 0 for nil and n for the nth type. Any other `Kind` is a value of a type that the code does not mention, so a proof covers callers that pass one. The report explains the structure.

Vergo rejects these uses:

- In a Lean contract, a method call on an interface that can hold types which the code does not list. Call the method inside a case that names one type, or give the interface an unexported method, as below. In a rule, the method of any other type is [code that Vergo does not know](#calls-to-code-that-vergo-does-not-know).
- A type assertion to another interface, unless [a value from outside](#calls-to-code-that-vergo-does-not-know) may have its methods, or a conversion to one when the type is not known.
- A comparison of two interfaces. A comparison with nil is fine.
- A change to a struct or slice after an interface holds it.

[Milestone 93](history/milestones/milestone-93.md) has examples and proofs.

### Calls to code that Vergo does not know

Services get a store, a client or a clock from outside, as an interface or a function:

```go
type Service struct {
	Store Store
	Now   func() int64
}

func (s Service) Balance(id int) (int, error) {
	n, err := s.Store.Get(id)
	if err != nil {
		return 0, err
	}
	return max(n, 0), nil
}

func RuleBalance(s Service, id int) bool { n, _ := s.Balance(id); return n >= 0 }
```

Vergo cannot know what `Get` does, so the model lets it return any `int` with any error. Two calls are unrelated, even with the same arguments and also in a loop. A proof therefore covers every store that keeps to the assumptions in the report:

- Every such call returns. It does not panic or run forever.
- It changes nothing that the checked code uses.
- An interface or function in the input of a rule is not nil. If your code leaves one out, as in `Service{}`, a call still counts as a panic.

`time.Now()` works the same way: each call returns any time, also an earlier one than the last call. Only if Vergo finds no proof that way, it tries again and [assumes a steady clock](rules.md#a-steady-clock). `time.Since(t)` and `time.Until(t)` ask for the time and subtract. `os.Getenv` and `os.LookupEnv` return any text, and any Boolean with it. Two reads of one variable can differ, because other code can change it in between. The model does not know that `os.LookupEnv` returns an empty text for a missing variable.

In a rule, the functions of `math/rand` and `math/rand/v2` that return a number, such as `rand.IntN(n)`, `rand.N(d)` and `rand.Float64()`, return any number in the range that Go documents, a new one for each call. They panic if `n` is not positive. The report names this assumption. The methods of a `*rand.Rand`, `rand.Perm` and `rand.Shuffle` are rejected.

An argument can be a number, a string, an error, an interface, or a struct or array of these. It can also be [a slice, map or pointer that the code is done with](#hand-over-a-list-map-or-pointer), [a function](#hand-over-a-function) or [a context](#contexts). For an argument of type `any`, as in `log.Info("sent", "id", id)`, Vergo has to see a plain value, such as a number or a string. A result can be a number, a string, a Boolean, an error, another interface with methods, an iterator, a slice, a struct of these or a pointer to one. Vergo rejects a result that is an array, map, channel, `any` or any other function, and a slice of slices or of errors.

A list or an interface from outside works like this:

```go
type Supplier interface {
	Offers(sku string) []Offer
	Partner() Supplier
}

func Best(s Supplier, sku string) int {
	best := 0
	for _, o := range s.Offers(sku) {
		best = max(best, o.Discount)
	}
	return best
}

func RuleBest(s Supplier, sku string) bool { return Best(s, sku) >= 0 }
```

- The list can have any length and any elements. Another call can return another list, so read it once if two places need the same one: `offers := s.Offers(sku)`.
- An interface or pointer that a call returns can be nil, also inside a list. Only the inputs of a rule are not. Check it, as in `if p := s.Partner(); p != nil`, or `vergo try` finds the panic.
- The code cannot write to such a list or append to it, because the code outside may keep it. Copy the elements that you need into a list of your own.
- Code can ask for more methods, as in `if c, ok := s.(io.Closer); ok`. The answer can be yes or no. This works for a value that can have none of your own types.
- A list can mix your own types with ones that Vergo does not know, as in `[]Supplier{stored{}, s}`. Vergo follows the methods of the types that it knows.

[Milestone 117](history/milestones/milestone-117.md) has examples and proofs.

#### Hand over a list, map or pointer

The code outside can change a list that it gets, now or later. So after the call, the code can read nothing that the list, map or pointer leads to:

```go
func Send(s Store, ids []string, size int) (sent int, err error) {
	var batch []string
	for _, id := range ids {
		batch = append(batch, id)
		if len(batch) < size {
			continue
		}
		if err := s.Save(batch); err != nil {
			return sent, err
		}
		sent += len(batch)
		batch = nil // batch = batch[:0] would write to a list that the store has.
	}
	return sent, nil
}
```

The length of the list is still known, as in `sent += len(batch)`. Read what else you need before the call, or hand over a copy, as in `slices.Clone(ids)`. A rejection says "read of something that code from outside may have changed" and names the read.

#### Hand over a function

Stores often call a function for each row, or inside a transaction:

```go
func Count(s Store, limit int) (n int, err error) {
	err = s.Each(func(id string) bool {
		if n >= limit {
			return false
		}
		n++
		return true
	})
	return n, err
}

func RuleCount(s Store, limit int) bool { n, _ := Count(s, limit); return limit < 0 || n <= limit }
```

The model runs the function in a loop. Nothing is known about how often, or with which arguments, and the code outside can ignore what the function returns. So a proof covers a store that never calls it, and one that goes on after `false` or an error. `RuleCount` needs the test in the function for this reason.

A `for` loop over an iterator from outside, as in `for id := range s.IDs()`, works the same way.

Reports state one assumption: the code outside calls the function only before its own call ends, one call at a time. Vergo rejects a function that itself gets a function, one in a field or a variable that a branch sets, and one that calls another function literal of the same function if both change variables.

#### Contexts

A `context.Context` is an interface whose `Err` can return any error or nil, and it can end between any two calls. These work:

- `ctx.Err()`, and a `select` that waits for `ctx.Done()`, `time.After`, a timer or `default`
- `context.Background`, `TODO`, `WithCancel`, `WithTimeout`, `WithDeadline` and `WithValue`
- `ctx.Value(key)` with a type assertion

Reports state the assumption that contexts behave as their documentation says: once the channel from `Done` is closed, `Err` returns an error, and always the same one. A proof cannot use how long something takes. Vergo rejects a `select` with any other channel.

A rule can also put a pointer to a struct of its own into a context, as code with sessions does, and hand the context to the code that it checks:

```go
func RuleVisitorReadsBack(language, name, value string) bool {
	vs := NewVisitors(&oneVisitor{language, true})
	ctx, _ := vs.Load(context.Background(), "t")
	vs.Put(ctx, name, value)
	return vs.Text(ctx, name) == value && vs.Changed(ctx)
}
```

This works because the rule makes the context, the struct and the store `oneVisitor`, so Vergo can follow each pointer to its struct. The proof covers this store with every input of the rule. It says nothing about other stores. [Milestone 137](history/milestones/milestone-137.md) has the details and limits.

The same step follows a value of type `any` whose type the rule shows, through generic functions, type switches, `reflect.TypeOf` and code of other modules. So `cast.ToString(n)` and `settings.SetLimit(any(n))` have a model for a whole number `n`, but not for a value of type `any` that the rule gets as an input ([Milestone 139](history/milestones/milestone-139-results.md)).

#### Checksums

`sha256.Sum256` and `sha256.New` with `Write`, `Sum` and `Reset` work, also with `io.WriteString` and `fmt.Fprintf` into the hash, and so does `hex.EncodeToString`. The method `EncodeToString` of `base64.StdEncoding`, `URLEncoding`, `RawStdEncoding` and `RawURLEncoding` works too, but not that of an encoding that your code makes. A proof can use that the same bytes have the same checksum, and that a checksum has 32 bytes. It cannot use that different bytes have different checksums, because that is not true for all of them. Go computes checksums in assembly on most processors, so Vergo assumes this. A [separate proof](../stdlib/README.md#sha-256) covers Go's own Go code. Other hashes are rejected.

[Milestone 125](history/milestones/milestone-125.md) has examples and proofs for all four.

This works in rules only. `vergo add` and `vergo conform` refuse a function with such calls, because a Lean contract has no way to say what a call returned. `vergo try` [writes the missing code itself](rules.md#code-from-outside). [Milestone 105](history/milestones/milestone-105.md) has the details.

#### Change a struct from a store

A service often loads a struct, changes it and hands it back:

```go
func (s *Service) Promote(id int) error {
	u, err := s.Store.Load(id)
	if err != nil {
		return err
	}
	if u == nil {
		return errMissing
	}
	u.Role = "admin"
	return s.Store.Save(u)
}
```

The store can keep the pointer, change what it leads to, and return the same pointer again. So Vergo accepts this only under two rules, which it checks in every function that the code calls:

- After a write to a struct from outside, the code reads it only through the same variable. It cannot read another struct of that type that it had before.
- After the code hands a pointer over, it reads nothing that the pointer leads to. Read what you need first, or load the struct again. A pointer that the code had before it made the new struct is another one, so it can still be read.

A rule can check what the code returns. It cannot check what the store got, because the model does not record it. [Milestone 106](history/milestones/milestone-106.md) lists what is rejected.

### Methods of a sealed interface

An interface with an unexported method is sealed: only the package that declares it has types for it. Vergo then lists all of them, and follows a method call into each:

```go
type Promotion interface {
	Apply(cents int64) int64
	isPromotion()
}

func PriceAfter(p Promotion, cents int64) int64 {
	if p == nil {
		return cents
	}
	return p.Apply(cents)
}
```

A rule about `PriceAfter` covers every type that implements `Promotion`, a nil interface and a nil pointer inside it. If a type has its methods on the value, such as `func (AmountOff) Apply`, then `*AmountOff` implements the interface too, and Go panics when that pointer is nil. `vergo try` finds this case. With methods on the pointer that accept nil, there is no such case.

Go leaves one way around the seal. Another package can embed an exported type, or the exported interface, and then replace the exported methods. Vergo looks for this in the packages of your module, except in tests, and rejects the call if it finds one. Otherwise the report says that Vergo assumes it for packages elsewhere. No assumption is needed if the types and the interface are all unexported.

Vergo rejects a sealed interface if one of its types is generic, is declared inside a function, gets the called method from an embedded field, or holds a value of the same interface again.

A struct can also get its methods from such an interface, as a `Job` that embeds a `schedule` does. Vergo follows `job.next(now)` if the code shows which value the field holds. A function that fills in the job can choose it on several paths. Vergo rejects a job whose schedule is another job, and code that changes the value behind the interface later. [Milestone 138](history/milestones/milestone-138.md) has examples and proofs.

[Milestone 96](history/milestones/milestone-96.md) has examples and proofs.

## Pointer inputs

A function that changes structs can also take pointers to one struct type and call its pointer methods:

```go
func RuleTakeNeverNegative(a *Account, n int64) bool {
	return a == nil || a.balance < 0 || !a.Take(n) || a.balance >= 0
}
```

The proof covers nil and pointers to the same struct. A contract for an ordinary function sees one identity and one snapshot for each pointer, and the final snapshots after the results. `vergo explain` shows them.

- The struct can hold numbers, booleans, strings and structs of these. The other inputs can be numbers, booleans and strings.
- Check a pointer for nil before you call a method on it. Vergo rejects a call where the pointer can be nil.
- The function cannot loop or divide. It cannot call a method that loops, that takes another pointer, or that both writes and can panic.
- Do not read a field in the same statement as a call that may change it, also through another pointer.

[Milestone 54](history/milestones/milestone-54.md) has examples and proofs.

A rule can do more with a pointer that nothing else leads to. Its struct can hold lists, and the methods can loop and replace these lists:

```go
func RulePruneKeepsNew(q *Queue, now, i int) bool {
	if q == nil {
		return true
	}
	q.Prune(now)
	return i < 0 || i >= len(q.runs) || q.runs[i] > now
}
```

Vergo then works on a copy of the struct, which is made after the test for nil. Start the rule with this test. The rule cannot have a second input that could lead to the same struct or a part of it, such as another `*Queue` or a `[]Queue`. The code cannot keep the pointer or change it to another one.

## Error results

A Go `error` result becomes a Lean `Bool` that is `true` when the error is non-nil and `false` when it is nil. This is enough for most functions. Code that asks which error it has gets [a larger model](#look-at-an-error). State both cases in the contract, as in this one for `Divide(x, y uint64) (uint64, error)`.

```lean
def Contract : Prop :=
  ∀ x y, ∃ quotient failed, implementation x y = .done (quotient, failed) ∧
    (failed = true ↔ y = 0) ∧ (failed = false → quotient = x / y)
```

Errors can come from `nil`, `errors.New` or the error result of a helper, including on a return inside a loop. They can also come from three other places:

- **`fmt.Errorf`**, with or without `%w`. Formatting calls the `Error`, `String`, `GoString` or `Format` method of an argument, and that code could loop forever or change a variable. Vergo accepts an argument with such a method only when it can model the method and show that it always returns. An argument can also be an interface, as in `fmt.Errorf("bad value %v", v)` with `v any`, or a list that the function passes on, as in `fmt.Errorf(format, args...)`. If Vergo cannot see what is in it, it assumes that printing the value returns and changes nothing, and the report says so. `%T` prints only the type, so it needs no assumption. Other arguments that hold pointers, maps, functions or channels are rejected, except for an error that Vergo already models.
- **A package variable** such as `var ErrFull = errors.New("full")`, when nothing else in its package writes it or takes its address. It can also be set once in an `init` function, as in `func init() { Error = inner.Error }`. Vergo looks for code that changes it in every package that the checked code needs. The report says that a package outside of these could still do so.
- **A value of your own type** with an `Error` method, such as `&RangeError{Value: n}`. The error is then non-nil, even around a nil pointer. The model has the fields only if the code [looks for them](#look-at-an-error).

[Milestone 45](history/milestones/milestone-45.md), [Milestone 52](history/milestones/milestone-52.md) and [Milestone 82](history/milestones/milestone-82.md) have more about these.

### Look at an error

A function can take an error, keep it in a struct or a slice, and ask which one it is:

```go
func WrongField(err error) string {
	var wrong *FieldError
	if errors.As(err, &wrong) {
		return wrong.Field
	}
	return ""
}
```

`errors.Is` works with a package variable such as `ErrNoParcel` or `io.EOF`. `errors.As` and `errors.AsType` work with a type that is not an interface. You can also write `err == ErrNoParcel`, and use a type assertion or a type switch. An error that `fmt.Errorf` wraps with `%w` is found, and so is one in your own struct if its `Unwrap` method just returns a field.

In Lean such an error is a structure, like any other [interface](#interfaces-and-type-switches). `Kind` is 0 for nil and n for the nth of the error variables and types that the code looks for. The fields that start with `Is`, `As` and `In` say what `errors.Is` and `errors.As` find in the errors that it wraps. A parameter can have any values there, so a proof covers every error that a caller can pass. `vergo explain` shows the structure.

If such an error comes from outside the checked code, `errors.Is`, `errors.As` and `fmt.Errorf` can call methods that Vergo has not seen. Vergo assumes that they always return, change nothing and answer the same each time. The report says so where it matters.

You can check that a function returns the very error it received, as in `err == findErr`. When neither error is known, Vergo assumes that errors from outside the checked code hold values that Go can compare and that equal themselves. Reports name this assumption (`comparable_errors`). Two different errors can have the same message. The proof compares their identities.

A comparison with nil or a known package variable needs no such assumption. You can also make an error in the rule with `boom := errors.New("boom")` and compare the result with `boom`.

Vergo rejects:

- A comparison that needs the new assumption if the module declares an error type that can make equality panic or fail for a value compared with itself. Examples include a slice of messages and a struct with a floating-point field. Vergo also refuses this model when it cannot track the identity of an error made inside the code.
- `errors.As` with an interface, `errors.Join` and `errors.Unwrap`.
- A read of an error inside a value that the code looks for, as in `step.Err` after `errors.As(err, &step)`.

[Milestone 100](history/milestones/milestone-100.md) has examples and proofs.

### Read the message of an error

A rule can say what an error tells its reader:

```go
func RuleMissingLimitNamed(topic string) bool {
	_, err := Interests{Limits: map[string]int{}}.LimitFor(topic)
	return err != nil && err.Error() == "no limit for "+topic
}
```

- `errors.New(text)` gives the message `text`. Vergo reads this in Go's own source.
- `fmt.Errorf` with a constant format gives the text that `fmt.Sprintf` would write, with `%w` like `%v`. This is an assumption that the report names, and [a test](../stdlib/README.md#the-message-of-fmterrorf) supports it. The same verbs work as for [`fmt.Sprintf`](#format-a-text).
- The `Error` method of your own type runs like any other method.
- An error from a caller or from outside code can have any message.

Vergo rejects the message of an error that `strconv` or another package makes in a type of its own, `%w` with a value of your own type instead of an `error`, and formats that are not constant. In Lean the message is the last field of the structure.

[Milestone 130](history/milestones/milestone-130.md) has examples.

## Nil and empty

Go code often gives nil a meaning of its own, such as "leave the tags as they are" in a request to change something. Where the checked code compares a slice or a map with nil, as in `if change.Tags != nil`, the model also says whether it is nil. This works for parameters, results of your own functions, struct fields and local variables. Vergo follows the value through assignments, calls, `append`, slicing, `make`, literals and copies.

Vergo rejects the comparison if it cannot tell, for example for:

- a slice or map that code from outside returns directly, or that is an element of another slice or map;
- a variable that a loop can set to values that are sometimes nil and sometimes empty;
- `append(xs, ys...)` where `ys` is always empty, and `xs[a:b:c]`.

In all other code, nil and empty are the same in the model, because the code cannot see a difference. Write a rule in Go for code that compares with nil. A Lean contract does not support it yet.

[Milestone 130](history/milestones/milestone-130.md) has examples.

## Package variables and calls into other packages

A call into another package is translated from its Go source, so `utf8.DecodeRuneInString` or `bits.RotateLeft64` works like a function of your own. A function that ends in assembly is rejected, except for searches in a string.

The functions of package unicode for one character, such as `unicode.IsLetter`, `unicode.IsPrint` and `unicode.In`, work as well. Their tables are large, so `vergo verify` often runs out of steps for a rule about code that uses them.

### Search a string

Go's searches for one byte are written in assembly on most platforms. Vergo does not translate them. It assumes that they return the first position of the byte, or -1, and the number of times it occurs. Every report about code that uses them states this assumption, and tests compare it with real Go.

With it, `strings.Contains`, `Index`, `Cut`, `Count`, `IndexByte` and `ContainsRune` work when the text to look for is a constant of one byte, as in `strings.Cut(s, "=")`. `strings.Split`, `SplitN` and `SplitAfter` work with such a separator too ([Milestone 77](history/milestones/milestone-77.md)). The byte passed to `IndexByte` can also be a variable. [Milestone 60](history/milestones/milestone-60.md) has the details.

`strings.Contains`, `Index`, `Cut`, `Count` and `Split` also work for a longer constant, as in `strings.Contains(url, "://")`. For these, Vergo assumes that `strings.Index` returns the first position of the text, or -1. Reports state this as a separate assumption, and tests compare it with real Go. The text can also be an input, as in `strings.Split(line, sep)`, under the same assumption. [Milestone 90](history/milestones/milestone-90.md) has examples and proofs.

`strings.IndexAny`, `LastIndexAny` and `ContainsAny`, and those of package bytes, look for any character of a set, as in `strings.ContainsAny(name, " \t/")`. The set can be a constant or an input. Vergo does not translate their code, which uses assembly and a table of bits. It assumes that they return what a plain loop over the characters returns, and the report says so. Tests compare the loop with Go for all short texts, also with bytes that are not UTF-8. With a set of one ASCII character, `IndexAny` and `ContainsAny` for strings need only the assumption about searches for one byte.

### Write to a log

A function can call `log.Printf`, `log.Println`, `slog.Info` and the like, or the same methods of a `*log.Logger` or `*slog.Logger` in a struct or a parameter. A log has no place in the model. Vergo assumes that such a call returns and changes nothing that the checked code uses, and reports say so. A method of a `nil` logger panics, as in Go, so a rule about such code needs a logger that is not nil.

The values can be numbers, Booleans, strings, errors, and other values without methods of their own that print them. These are still rejected: a list of values, as in `log.Printf(format, values...)`, attributes such as `slog.String("key", v)`, `logger.With`, `log.Fatal`, and a `defer` that writes to a log. A rule cannot say what the log contains.

In a rule, the logger can also be one that the rule or the checked code makes with a handler of its own, as in `slog.New(&discard{})`. Vergo then runs the code of `log/slog` with this handler. That works if `Enabled` of the handler returns false for the calls that the rule reaches, so nothing is written ([Milestone 139](history/milestones/milestone-139-results.md)).

### Parse a number

`strconv.Atoi`, `ParseInt`, `ParseUint` and `ParseBool` are translated from their Go source. The base and the size must be constants, as in `strconv.ParseUint(s, 10, 16)`. You can return the error, or wrap it with `fmt.Errorf`. For that, Vergo assumes that the `Error` method of `strconv.NumError` always returns and changes nothing, and reports say so. [A proof and a test](../stdlib/README.md#errors-from-strconv) support this. [Milestone 82](history/milestones/milestone-82.md) has a proof about a parser of port numbers.

For Go rules, Vergo models `strconv.ParseFloat(s, 64)` under the named `parse_float64` assumption. The width must be a constant 64. The report says that each call returns without panicking or changing other state the code uses. On success the value can be **any float64**, including NaN, either infinity and negative zero. On failure the error is non-nil and the value is positive zero or either infinity.

A rule can prove that a caller checks the result before using it. For example, this function always returns a finite number with a clear sign bit.

```go
func Amount(s string) float64 {
	x, err := strconv.ParseFloat(s, 64)
	if err != nil || math.IsNaN(x) || math.IsInf(x, 0) || math.Signbit(x) {
		return 0
	}
	return x
}

func RuleAmount(s string) bool {
	x := Amount(s)
	return !math.IsNaN(x) && !math.IsInf(x, 0) && !math.Signbit(x)
}
```

A check for `x < 0` alone misses negative zero. Go also accepts `"NaN"` and `"+Inf"` without an error. Only error nilness is available in the model. Looking at the error text, checking `errors.Is(err, strconv.ErrRange)` or inspecting a `*strconv.NumError` is unsupported. Use Go tests or `vergo try` for syntax, rounding and exact error details. The proof does not connect a result to its input text, even for a literal. Two calls on the same string can give different answers in the proof.

### Write a number and trim a text

`strconv.Itoa`, `FormatInt`, `FormatUint` and `AppendInt` are translated from their Go source too, for a constant base, so `"v" + strconv.Itoa(n)` works. So do `strings.TrimLeft`, `TrimRight` and `Trim` with a constant set of ASCII characters, as in `strings.TrimLeft(size, "0123456789")`. `vergo verify` proves rules [about trimmed texts](rules.md#rules-that-trim-strings) and [about `Itoa` and `FormatInt`](rules.md#rules-about-numbers-in-texts). [Milestone 91](history/milestones/milestone-91.md) has two proofs.

`panic(fmt.Sprintf("bad name %q", name))` and `panic(err)` work as well. The model records that Go panics, not the message.

### Format a text

`fmt.Sprintf("%s:%d", name, n)` works for a constant format with the verbs `%s`, `%d` and `%v`, and with strings and whole numbers as arguments. `%d` can have a width up to 100, as in `%04d`, `%4d` and `%-4d`. Other flags and widths are rejected. fmt finds out the types of its arguments while it runs, so Vergo does not translate it. It assumes that the result is the format with each verb replaced by the string, or by the decimal digits of the number, filled up to the width. Reports state this assumption, and tests compare it with real Go. For whole numbers, [a proof about Go's code](../stdlib/README.md#numbers-in-fmt) supports it. `vergo verify` proves many rules about such texts, for example that two orders never have the same label. [Milestone 92](history/milestones/milestone-92.md) has examples and proofs.

### Build a text

A function can write to a local `strings.Builder`, also in a loop, with `WriteString`, `WriteByte`, `WriteRune`, `Write` and `fmt.Fprintf(&b, ...)`. It can use `String`, `Len`, `Grow` and `Reset`, and pass `&b` to another function that writes to it and has no results. Do not copy the builder, keep it in a struct or use it in a function literal.

`strings.ToLower`, `ToUpper`, `Join`, `Repeat`, `Map`, `Fields`, and `Replace` and `ReplaceAll` with a constant old text work too, and so do `[]rune(s)`, `string(r)` and `string(runes)`. [Milestone 98](history/milestones/milestone-98.md) lists what does not work yet.

### Pass a function

Vergo follows a function value when the code shows which function it is. That covers a method such as `decode(r.ReadByte)`, a method named by its type such as `slices.IsSortedFunc(runs, time.Time.Compare)`, functional options such as `New(name, WithRegion("eu"))`, a list of checks, and literals given to your own helpers or to `slices.ContainsFunc` and `sort.Search`. A literal can read and change the variables around it, and write to a map that the function made. It cannot change a named result, or a variable from the header of a loop or `if`.

The function can come from another one that keeps a count or changes its argument first:

```go
func WithPort(p int) Option {
	return func(c *Config) {
		if p <= 0 {
			p = 8080
		}
		c.Port = p
	}
}
```

A struct can hold functions too, as in `Option{apply: func(c *Config) { … }}` or a list of `Check{Name: "empty", OK: notEmpty}`. Vergo follows such a struct if nothing changes it after it is made. The code can read its fields, call its functions and its methods, compare a function with `nil` and pass the struct on.

The code can also choose the functions while it runs:

```go
checks := []Check{notEmpty}
if policy.MaxLength > 0 {
	checks = append(checks, shorterThan(policy.MaxLength))
}
for _, check := range checks { … }
```

- A list can get functions on some paths, outside loops. Two appends to one list, as in `a := append(checks, x); b := append(checks, y)`, are rejected, because the second one can write to the same place.
- A branch can assign another function to a variable, a parameter or a field, as in `if !ok { run = fallback }`.
- A map can lead from constants or texts to functions. A call of a missing or `nil` function panics.
- A package variable can hold a list, a table of rules or a map with functions, if the code of the package never changes it. The report lists it as an assumption.
- A function can return the list, as in `for _, check := range policy.Checks()`, or a function that makes it. Such a function needs one place where it returns. Each call makes a new list.
- Methods can add functions to a struct that the function made, as in `mux.Handle("size", size)` or `chain.Use(trim).Use(lower)`. The code can then only use its fields and call its methods. It cannot copy the struct, pass it to another function or use it in a function literal.

Options often write to one struct. It can be a local variable, as in `opt(&f)` or `f.apply(opts)`, or the result of a function that returns the address of a new struct, or nil:

```go
func InRange(key string, opts ...RangeOption) RangeQuery {
	f := RangeQuery{from: []byte(key)}
	for _, opt := range opts {
		opt(&f)
	}
	return f
}
```

[Milestone 140](history/milestones/milestone-140-results.md) has an example.

A function that takes any function, or that returns one or a list of them, cannot be modeled on its own. Write a rule about a call that says which function it is. A list or map of functions that grows in a loop is rejected, and so is a function that comes back beside another result. [Milestone 94](history/milestones/milestone-94.md), [Milestone 116](history/milestones/milestone-116.md) and [Milestone 138](history/milestones/milestone-138.md) have examples and proofs.

### Loop over an iterator

A loop can go over an iterator of your own, or over one from Go's library, such as `strings.SplitSeq(s, ",")`, `strings.Lines(s)`, `slices.Values(xs)` or `slices.Backward(xs)`:

```go
func (o Order) Weights() iter.Seq[int] {
	return func(yield func(int) bool) {
		for _, line := range o.Lines {
			if !yield(line.Weight) {
				return
			}
		}
	}
}

func (o Order) TooHeavy(limit int) bool {
	for w := range o.Weights() {
		if w > limit {
			return true
		}
	}
	return false
}
```

The loop can use `break`, `continue`, labels and `return`, and an iterator can go over another one. `slices.Collect` and `slices.Sorted` work with these iterators as well.

If the loop can stop early, the iterator has to return as soon as `yield` returns false, as in `if !yield(x) { return }`. One that does more work after that is rejected. So is an iterator that the function gets from an unknown caller. The separator of `strings.SplitSeq` must be a constant, as for `strings.Split`. [Milestone 116](history/milestones/milestone-116.md) has the details.

### Sort a slice

Vergo models `slices.Sort`, `slices.SortFunc`, `slices.SortStableFunc`, `sort.Slice`, `sort.SliceStable`, `sort.Ints`, `sort.Float64s` and `sort.Strings`:

```go
func ByPrice(items []Item) []Item {
	out := slices.Clone(items)
	sort.Slice(out, func(i, j int) bool { return out[i].Price < out[j].Price })
	return out
}
```

It does not translate them. It assumes that they keep the elements and put them in the order of the comparison. Only `slices.SortStableFunc` and `sort.SliceStable` promise something about elements that compare as equal. Reports state this assumption, and tests compare it with real Go. For the three functions of package `slices`, [proofs of Go's own code](../stdlib/README.md#sorting-other-types) support it. A test shows that `sort.Slice` and `sort.SliceStable` run the same code. `vergo verify` can then [prove rules about the result](rules.md#rules-about-sorted-lists).

The function must sort its own slice, such as a copy that it made, or a slice in a field of a pointer receiver. The comparison can call helpers and use other variables. It cannot loop, panic, change something, or read another slice by the index `i`. It can use `cmp.Compare` or `strings.Compare` for strings. Vergo does not translate the second one, which is assembly on most platforms. It assumes that the result is -1, 0 or 1 in the order of `<`, and the report says so. It can sort a part of the slice, as in `slices.Sort(xs[1:])`, if the comparison uses no variable around it. `sort.Sort` has no model. [Milestone 104](history/milestones/milestone-104.md) has examples and proofs.

Floating-point numbers sort in the order of `cmp.Less`, so every NaN comes first. The numbers 0 and -0 compare as equal, and so do any two NaNs, so the model says nothing about their order.

`slices.Reverse` and `slices.Compact` also change a slice of the function's own, and `sort.SearchInts`, `sort.SearchStrings` and `sort.SearchFloat64s` search in any slice. After `ys := slices.Compact(xs)`, use only `ys`. Vergo rejects code that reads the old slice `xs` again, because its elements have moved. The [next section](#insert-into-a-list-and-remove-doubles) says more about `slices.Compact`.

### Insert into a list and remove doubles

```go
func Moved(ids []int, at, id int) []int { return slices.Insert(slices.Clone(ids), at, id) }

func RuleMovedShiftsRest(ids []int, at, id, k int) bool {
	return at < 0 || k < at || k >= len(ids) || Moved(ids, at, id)[k+1] == ids[k]
}
```

Vergo models `slices.Insert`, `slices.Compact` and `slices.CompactFunc` for elements of any type that it supports. It does not translate their code, which depends on the capacity of a slice. It checks that your Go has the code that it knows, uses shorter code instead, and assumes that both give the same result. Reports say so. Separate proofs about [Insert](../stdlib/README.md#inserting-into-a-slice) and [Compact](../stdlib/README.md#removing-repeated-elements) support this.

These functions can change the list that they get. Vergo rejects code that reads the old list after the call, such as `b := slices.Insert(a, i, x)` followed by `a[i]`. Pass `slices.Clone(a)` if you still need `a`.

[Milestone 132](history/milestones/milestone-132.md) has examples and proofs.

### Helpers that change a list

```go
// addUnique uses the memory of its argument.
func addUnique(days []int, day int) []int {
	days = append(days, day)
	slices.Sort(days)
	return slices.Compact(days)
}

func Days(days []int, day int) []int { return addUnique(slices.Clone(days), day) }

func RuleDaysSorted(days []int, day int) bool { return slices.IsSorted(Days(days, day)) }
```

A helper can change elements of a list that it gets, and return that list or nothing. The caller then reads the new elements. The helper can also be a method of a struct that holds the list, or get a part of the list, as in `fill(xs[2:])`. `copy(xs[i+1:], xs[i:])` works too, and so do other calls of `copy` that change a list of the function's own.

Vergo rejects code if it cannot tell which list a name stands for:

- Code that reads the list through a second name after the call, such as `ys := sorted(xs)` and then `xs[0]` when `sorted` returned a shorter list.
- A call beside a read of the same list in one statement, such as `xs[0] + first(xs)`, where Go leaves the order open.
- A helper that keeps the list in a struct or in a function value.
- A rule that lets a helper change one of two inputs of the same type. The two could share memory.

[Milestone 138](history/milestones/milestone-138.md) has examples and proofs.

### Read a table

A function can read a package variable that only its declaration sets, such as `var maxRetries = 5` or `var limits = map[string]int{"free": 10, "pro": 100}`. The variable can hold numbers, Booleans, strings and errors, and arrays, structs, slices and maps of them, with up to 1,024 elements or 128 keys. It can go to functions that only read it, [including a pointer to a table](history/milestones/milestone-81.md) such as the ones in the unicode package. A missing key gives the zero value, and an index outside a slice panics, as in Go.

A table can also hold slices, more tables and structs with slices, and its keys can be structs:

```go
var grants = map[Role][]string{"admin": {"read", "write"}, "viewer": {"read"}}

func Can(role Role, action string) bool { return slices.Contains(grants[role], action) }
```

The slices of one table can have up to 1,024 elements together. The code can read them, copy them and pass them to functions that only read them. [Milestone 107](history/milestones/milestone-107.md) has examples and proofs.

Nothing else in the package can write the variable, take its address, or return or pass on a map from it. A slice of numbers, strings or Booleans can be returned, kept in a struct and passed on, if the code of the package never writes its elements ([Milestone 140](history/milestones/milestone-140-results.md)). If something does, the message names the function. A string needs an initial value, because a linker flag could set it otherwise.

The report names each variable and states the assumption that nothing outside the Go code of its package changes it. Check that yourself for an exported variable, for a slice that other packages get from a function or a struct, and for a string that your build sets with `-ldflags -X`. [Milestone 64](history/milestones/milestone-64.md) lists what is rejected, and [Milestone 56](history/milestones/milestone-56.md) covers tables of bytes.

## Maps from the caller

A function can take a map that it only reads, such as `env map[string]string`. It can look up a key, test it with `v, ok := env["PORT"]`, and call `len`. Keys can be numbers, Booleans and strings, and elements can be those or structs. Methods of a named map type work too. A caller, such as a Go rule, can pass its own map, the literal `map[string]string{"DEV": "1"}` or `nil`.

In Lean, a map is a list of pairs of a key and an element, and `m.lookup k` finds the first pair with that key. A contract over all lists therefore covers every map. A nil map and an empty map are both `[]`, unless the code [compares a map with nil](#nil-and-empty). Vergo rejects a write to a map from the caller. The function can fill and return [a map of its own](history/milestones/milestone-99.md).

A struct can hold such a map, as in `c.Labels["env"]`, and be an input, a receiver or a result. In Lean the field is again a list of pairs. The code can build the struct from a map argument or from a map that it has filled. A pointer method [can write to the map](#maps-that-a-method-changes) if nothing else uses it. Code that only reads can also reach the struct through [a pointer that may be nil](#pointers-that-may-be-nil). A function that never reads the field keeps the simpler model that [leaves it out](#fields-without-a-model). [Milestone 79](history/milestones/milestone-79.md) has the details.

An element can also be a list, an interface, a pointer, or another map, as in `map[string][]string`, `map[string]any` and `map[string]map[string]int`. An element that is a map or a list has to be read or replaced, not changed, unless the function or the struct [owns the map](#maps-that-a-method-changes). A pointer in a map can only be read through.

The elements can also be of a type that has no model, such as `*big.Int`, a function, a channel or an interface. The function can then ask for `len(m)`, loop over the keys and look for one with `_, ok := m[k]`. Every use of an element is rejected, and the report says that the elements are not modeled.

A function can loop over such a map with `for k, v := range m`. The model visits the distinct keys in the order of the list, so a contract over all lists also covers every order that Go can pick. Go can change the order between loops, so Vergo rejects a function that can loop over the same map twice in one call, also through the functions it calls. [Milestone 78](history/milestones/milestone-78.md) has the details.

A map that the function made, or that a call returned, has a list in the order of its writes, which Go does not follow. A loop over such a map works in two cases: it goes over [the sorted keys](#copy-a-map-and-sort-its-keys), or the order makes no difference. Vergo sees the second in loops like these:

```go
for name, n := range Count(words) {
	if name == "" || n > 9 {
		return false
	}
	total += n
}
```

Every early exit has to do the same, such as `return false` or `found = true; break`. Apart from that, the loop can only set a variable to one constant, count, or add up whole numbers, in variables that it does not read. Its expressions must not panic or call your functions, because the order would decide which call comes first. [Milestone 116](history/milestones/milestone-116.md#loops-over-a-map-of-the-function) has the details.

Such a loop can also fill another map of the function, or a list that the next statement sorts:

```go
settings := map[string]any{}
for name, v := range defaults() {
	settings[name] = v
}
names := make([]string, len(settings))
i := 0
for name := range settings {
	names[i] = name
	i++
}
sort.Strings(names)
```

A pass can read and write the other map at its own key, or at any key if every pass stores the same constant or adds to whole numbers there. The loop must not end early, change the map that it goes over, or read what another pass wrote. Vergo rejects `lower[strings.ToLower(name)] = v`, for example, because two names can give one key, and Go picks the one that comes last.

In a rule, the same holds for a loop over a parameter. A rule can therefore call `Total(m)` twice, or with a map that it made, if the order makes no difference in `Total`.

A loop can also look for the least or the greatest number, as in `if n < least { least = n }` or `most = max(most, n)`. It cannot keep the key of that number too, because two keys can have the same one. The elements can be pointers to structs that the function made, as in `all[key] = &Item{Price: price}`. [Milestone 140](history/milestones/milestone-140-results.md) has examples.

### Copy a map and sort its keys

A function can work on a copy of a map, and list its keys in order:

```go
func Settings(user map[string]string) map[string]string {
	out := maps.Clone(defaults)
	maps.Copy(out, user)
	return out
}

func Names(m map[string]int) []string { return slices.Sorted(maps.Keys(m)) }
```

Vergo also follows `maps.Values`, `maps.All`, `slices.Collect`, `slices.SortedFunc`, loops over these, and a loop that collects the keys before the next statement sorts them. A sorted list of keys is the same for every order in which Go visits the map, so this works for a map that the function made, too. An unsorted list counts as a loop over the map.

The code of `maps.Clone` is part of Go's runtime. Vergo does not translate it. It assumes that the function copies the entries, and reports say so.

`maps.Clone` returns nil for a nil map, and a write to a nil map panics. The model does not follow whether the copy is nil, so Vergo rejects such a write. Add the check that the code needs anyway, `if out == nil { out = map[string]string{} }`, or fill a new map with `maps.Copy`. `maps.DeleteFunc`, `maps.Insert` and `maps.Collect` have no model.

[Milestone 107](history/milestones/milestone-107.md) has examples and proofs.

The report states the assumption that nothing changes the map during the call. [Milestone 66](history/milestones/milestone-66.md) has the details. Maps with Boolean keys and `uint64` elements keep the older [model with shared memory](history/milestones/milestone-18.md), which allows writes.

### Maps that a method changes

A value receiver copies the struct, so its map initially shares entries with the caller. Vergo can follow a method that clones the field and immediately rewrites each key independently.

```go
type Counts map[string]int
type Batch struct {
	ID int
	Counts Counts
}

func (b Batch) Increment() int {
	b.Counts = maps.Clone(b.Counts)
	for k, v := range b.Counts {
		b.Counts[k] = v + 1
	}
	return b.ID
}
```

The caller keeps the original entries. A nil map stays nil because the loop makes no writes. A separate write to a nil map still panics in Go.

The loop can use a plain or named map and a helper whose entire body is `m[k] = v`, including a generic helper in the same package. Use a Boolean, integer or string key and a scalar value. Each pass must write only its current key using a scalar expression that cannot panic. Reading another entry can make the answer depend on which key Go visits first. The check also excludes writes through aliases and changes to referenced values, which a shallow clone still shares.

A pointer method can write to a map in a field of its struct, also under a lock:

```go
type Cache struct {
	mu    sync.Mutex
	items map[string]int
}

func (c *Cache) Put(key string, v int) {
	c.mu.Lock()
	defer c.mu.Unlock()
	if c.items == nil {
		c.items = map[string]int{}
	}
	c.items[key] = v
}

func (c *Cache) Get(key string) int { c.mu.Lock(); defer c.mu.Unlock(); return c.items[key] }

func RuleCache(c Cache, key string, v int) bool { c.Put(key, v); return c.Get(key) == v }
```

The method can also call `delete` and `clear`, replace the map, and compare the field with nil. A write to a nil map counts as a panic, so a rule about `Put` without the `if` is broken until it says that the map is not nil. In Lean such a field has two parts: `Made` is false for a nil map, and `Entries` is the list of pairs.

A write shows under every name of a map. Vergo therefore rejects the write if the map may have a second name, as after `m := c.items` in code that uses both, `d := c`, or `Cache{items: m}` with a map from the caller. It also rejects a method with a value receiver that writes, two structs from the caller with maps of the same type, and a loop over a map that the code writes to.

The elements of such a map can be lists and maps. The code can add to them, as in `s.rows[place][item] += n` and `s.names[key] = append(s.names[key], name)`:

```go
row, ok := s.rows[place]
if !ok {
	row = map[string]int{}
	s.rows[place] = row
}
row[item] += n
```

Here the change shows in the outer map too, and the model follows that. It assumes that a map that comes from the caller has no inner map under two keys, and that adding to a list in it does not write to memory that another list uses. Reports state both. Maps inside maps inside maps, an inner map that the code puts under two keys, and `maps.Clone` of a map whose inner maps change are rejected.

### Locks

A model describes one run without other goroutines, so `Lock` and `Unlock` have no effect on it, and Vergo leaves them out. This works for a `sync.Mutex` or `sync.RWMutex` in a field, also with `defer`. Vergo checks that the code never takes a lock that it holds and gives back every lock that it takes, on every path. It rejects code that copies or replaces a lock while it holds it.

The report states the assumption that each lock is free when the code starts. A proof says nothing about [data races](https://go.dev/doc/articles/race_detector), such as a method that forgot its lock.

## Variadic parameters

A function can end in a parameter such as `size ...int`. In Lean it is a list, like any other slice parameter, and a call without extra arguments passes `[]`. The extra arguments can be numbers, strings, Booleans, structs and [interfaces](#interfaces-and-type-switches), as in `...any`. A function with functional options such as `...Option` has no model on its own, but Vergo follows a call that names its options. [Milestone 68](history/milestones/milestone-68.md) has the details.

## Signed inputs and rendering evidence

Use `vergo explain` to inspect a function before writing its contract. A signed predicate can have Lean `Int` arguments even when Go accepts only a finite interval. For a signed input of width w the inclusive bounds are −2^(w−1) through 2^(w−1)−1. Use the selected platform for `int`. A `rune` always has width 32 and can be negative. Include the bounds as hypotheses when the claim needs them. A proof for every Lean integer is stronger, as in [ValidRune](../stdlib/unicode/utf8/ValidRune.lean).

The new acyclic interface accepts comparisons and signed conversions that preserve value on the entire input type. For example, `int64(i)` for an `int` works on both widths. Converting an `int64` to `int` narrows on 386. The new interface rejects unsupported arithmetic, shifts and conversions even if a contract restricts the inputs. Existing checked index and word adapters have their own operation rules.

The JSON field `render_interfaces` records binders, results, adapters, target widths, effects and callee interfaces. Numeric bounds are decimal strings to preserve 64-bit endpoints. Check the actual Lean type and padding for older adapters. The verification report binds this metadata and the model assumptions to the IR and Model hashes through `render_interfaces_sha256`. Rerun `vergo verify` to refresh receipts from older versions. A digest checks consistency and cannot establish that the translation is correct.

The `model_assumptions` inventory appears in `explain`, generated contract comments and verification summaries. Keys beginning with `access.` identify the qualified root, any callee path and a zero-based IR input. For example, `access.example.org/probe.Read.arg000000` describes input 0 of Read. Check each input for a stable read, exclusive access or shared snapshot. A helper's rule applies during its own call. A bounds failure can expose earlier writes in a loop even when a different function checks bounds before its first write.

Keys beginning with `erased.` identify assumptions about message construction, integer formatting, error constructors and package variables, even when a caller discards the result. Lowering records these facts before removing operations. Historical IR may lack them. Re-extract from source before relying on the inventory.

## Manifest v1

```yaml
version: 1
platforms: [linux/amd64, linux/386]
targets:
  - name: take
    engine: lean
    package: .
    func: Quota.Take
    profile: auto
    contract: verify/take/Contract.lean
    proof: verify/take/Proof.lean
```

Omit platforms to use the active Go target. A Lean target can have `platforms` of its own, which replace those of the file. That helps with a function that has Go code only for some processors. Each unique name selects one package by local path or import path and exactly one function or ordered machine list. Add records the resolved import path. Engine defaults to lean. Profile defaults to auto. Machines require auto. For existing advanced targets use `--profile`, `--spec` and repeated `--helper-proof` flags (manifest keys profile, spec and helper_proofs). Ordered, scan and mutable profiles use built-in specs. Move, sequence, lower-bound and slice-index provide the contract. See [existing examples](examples.md) for supported combinations. Unknown fields and engines fail.

## CI and review

Commit vergo.yaml, contracts, proofs and any helpers. Ignore `.vergo/`. In a clean, isolated job with pinned toolchains and a trusted Vergo binary run

```sh
vergo doctor
vergo verify --json --full > vergo-report.json
```

Lean source can execute code. Use a disposable environment without secrets or write credentials for untrusted contributions. Preserve the command exit status when collecting artifacts. All module commands accept --json and return one document with version, command, status, result and optional error with code and message. A projected success example omitting individual checks is

```json
{"version":1,"command":"verify","status":"ok","result":{"required":2,"completed":2,"passed":2,"failed":0}}
```

Review result.checks for the selector, platform, contract, proof, fingerprints, translation and property status. Require the full expected matrix. An edited manifest can remove a target. Review the manifest and propositions independently. A model_proved result covers the stated Lean proposition on the generated model. Translation agreement shares infrastructure with the generator. See [what a result means](guarantees.md). Other Go behavior, callers, package-wide correctness and compiler correctness remain outside that claim.

Use `vergo status` for local receipt freshness. For a recorded success whose inputs still match, status reloads the selected Go sources, regenerates the IR, interfaces, assumptions and Lean modules, and compares the generated evidence including helper and Audit hashes. This requires the build environment but skips proof execution. Stale or inconsistent records cannot count as current proofs. Inspect the recorded report under `checks[].report` with `--json --full` and rerun `vergo verify` to refresh older records.

The field `checks[].recorded` is true for results read from local receipts. A matching report shows consistency with the current source. It cannot authenticate an earlier Lean run or prove that the frontend preserved Go behavior. Receipts remain editable. Always use fresh verification in CI.

### What verify and status report

The text output has one entry per target, or one per platform when platforms disagree. `--json` is meant for scripts and agents. For each check it has the outcome in `status` and `error_code`, the command to run next in `rerun`, and the receipt's path in `receipt`. These fields appear when they apply.

| Field | Content |
| --- | --- |
| `diagnostics` | Up to three Lean errors with `file`, `line` from 1, `column` from 0, `message` and `goals`. Positions refer to your contract or proof. `generated` marks a position in a generated module instead. |
| `warnings` | A `code` and a `message`. Warnings never change the result. |
| `assumptions` | Conditions on the model, such as stable slice contents or a partial model. |

`--json --full` adds `inputs` and `report`, which hold the fingerprints, interfaces, obligations and complete Lean output. The receipt records the same evidence under `check.inputs` and `check.report`. Use the full form to archive or audit a run.

After a proof passes, Vergo checks whether the rule says anything about the code. `rule_ignores_code` means the rule never mentions the function. `rule_always_true` means Lean proved the same rule for an arbitrary function in place of yours. The search is short, so no warning does not mean that a rule is strong enough. Built-in specifications are not checked.

## Methods on named numbers

A type such as `type State int` can have methods, and Vergo models a value receiver of any integer or `bool` type as the first argument. A rule or another function can call such a method directly, through a struct that embeds the type, or in a loop.

```go
type State int

func (s State) CanEdit() bool { return s == Draft || s == Open }
```

The Lean model takes the number itself, so a contract covers every value of the underlying type, not only the declared constants. Say what should happen to `State(7)` too, or exclude it. Method expressions such as `State.CanEdit` are rejected. [Milestone 50](history/milestones/milestone-50.md) has examples and proofs.

A method can also change the number through a pointer receiver, as in `func (s *State) Close() { *s = Closed }`. The next section describes the model.

## Named slice methods

A pointer receiver can replace the slice, for example to append to it:

```go
type Tags []string

func (t *Tags) Add(tag string) { *t = append(*t, tag) }
```

The model is a struct with the one field `Value`, as if `Tags` were a struct with a slice in it. The caller must meet the same conditions as for [other methods that write](#writable-pointer-methods). A rule or a function can call such methods on its own variables. This also works for numbers, bools and strings. [Milestone 67](history/milestones/milestone-67.md) has examples and proofs.

A value receiver on a slice copies the header. Writing an element still changes the caller's backing array. Methods such as these use the same model as free functions taking the slice first.

```go
type ID uint64
type IDs []ID

func (s IDs) Len() int           { return len(s) }
func (s IDs) Less(i, j int) bool { return s[i] < s[j] }
func (s IDs) Swap(i, j int)      { s[i], s[j] = s[j], s[i] }
```

Select a concrete method with `vergo add .:IDs.Swap --name swap`. The visible elements are a Lean `List Nat` with unsigned 64-bit values. The length must fit a Go int. Both indices are signed on the selected target. Nil and empty slices have the same length and bounds behavior.

Keep contents stable for reads and lend the window exclusively for writes. The direct paths record `slice_read` or `slice_write` in the report. A successful update returns the final list. Specify every element, including those untouched by the method.

A failed bounds check returns `none`, which carries no memory. The [validator](../internal/core/direct_stores.go) checks straight-line stores separately. After the first write each access must reuse a checked index on the same window. This excludes a partial write before a later bounds panic. See the [Pgids replay](history/research/m10/README.md) for examples and limitations.

## Value structs and value methods

Use `-profile auto` and select a declared method by its Go type and name. From the repository root, inspect the generated interface first.

```sh
go run ./cmd/vergo emit -profile auto -pkg ./examples/records -func State.Step
go run ./cmd/vergo check -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean -proof examples/records/StepProof.lean
```

[State.Step](../examples/records/state.go) calls `Policy.Allows` and updates a copy of the receiver. The [contract](../examples/records/Step.lean) specifies both branches. A rejected request returns the original state, including its counter. On acceptance the remaining quota drops by exactly the cost, the counter increments modulo the target word size and the frozen flag stays unchanged. The [proof](../examples/records/StepProof.lean) splits on the two flags and the cost bounds. Changing the policy's inclusive limit to an exclusive one breaks the proof.

The same contract also [checks arbitrary sequences of calls](modules.md) against an independent ledger.

## Writing a contract

Import `Model` and open `GoRecords`. The receiver comes first, so `implementation s p cost` models `s.Step(p, cost)`. The model also contains the called method under `Callee0`. Multiple results use Lean products. For this example the generated interface is equivalent to

```lean
-- linux/amd64
structure GoRecords.State where
  f_Remaining : BitVec 64
  f_Accepted : BitVec 64
  f_Frozen : Bool
```

The extractor records fields in declaration order, including unexported fields. Each package-level named struct has a package-qualified identity in the IR. The renderer shares declarations across the call graph and numbers name collisions in sorted identity order. Anonymous types start at `Anonymous`. Inspect `emit` for the exact suffixes. Field projections use `f_` and the original spelling, with `blank0`, `blank1`, etc. for blank fields at those positions.

| Go field or argument | Lean representation in a record graph |
| --- | --- |
| bool | Bool |
| uint8, byte | BitVec 8 |
| uint32 | BitVec 32 |
| uint64 | BitVec 64 |
| uint | BitVec 32 or BitVec 64 according to GOARCH |
| int | Int with target-width wrapping for addition, subtraction and multiplication |
| string | List (BitVec 8) |
| [N]uint8 | Vector (BitVec 8) N |
| []uint64 | List (BitVec 64) |

When writing a contract over Go inputs, restrict signed inputs to the target's signed range, list lengths to the maximum Go int and blank fields to their zero values. Lean permits additional values. Defined scalar types use their underlying representation. The list model forgets nil versus empty and backing storage identity.

## Nested records and partial calls

A nested field is another generated structure. Lean declarations follow dependency order. Assigning `s.Inner.N` rebuilds each enclosing record while preserving all other fields. Struct equality descends into comparable fields. Strings and arrays are compared by content. A slice anywhere in a record rules out equality, and a conversion that changes nested struct tags remains unsupported.

Unsigned complement and variable shifts are available in auto record graphs. A possibly negative shift count introduces a `Vergo.Outcome` result in the function and its callers. Match `.done` or `.panic` explicitly in the contract. The [standard-library examples](history/early/stdlib-records.md) also document the narrow zone-identity and error abstractions.

## Supported boundary

A method's receiver may have fields of unsupported types while no reachable code uses them. So may the structs that a function takes by value or keeps in a variable. The fields are [left out of the structure and reported](modules.md#fields-without-a-model). Every other struct needs a model for all of its fields.

This section describes value methods. See [read-only](modules.md#read-only-pointer-methods) and [writable](modules.md#writable-pointer-methods) pointer methods for the separate snapshot model, which allows loops. A function can also [call pointer methods on a struct in its own variable](modules.md#pointer-methods-on-a-local-struct).

- Named and anonymous structs, including nested value structs, can have zero or more fields of the supported types. Literals, zero values, projections, local field assignments, swaps, comparable struct equality, direct calls and tuple returns use the same IR. Each assignment builds a fresh value, so earlier copies and other branches retain their old fields.
- Use concrete, non-generic struct value receivers and acyclic control flow. Pointer receivers, escaping addresses, dynamic method dispatch, bound method values, recursion and loops are outside this interface.
- Arrays and slices can hold any integer type. A slice field can be passed through, replaced, indexed or measured with `len`. `cap` is rejected. A function that compares a slice with nil works [only in rules](modules.md#nil-and-empty). A pointer method can also [write its elements](history/milestones/milestone-95.md). An element of an array field can be read and written, which changes only the copy. Existing operator restrictions still apply.
- The historical `move` and `sequence` contracts retain their two-field `Pool` interface and natural-number bounds. Use `auto` for new records. The two historical Move IR hashes changed with the schema format. The [replay](history/research/m3/README.md#method-and-limits) checks those hashes and the Milestone 4 Model digests separately while preserving the original pilot freeze.

## Mutable record references

Use `-profile auto` for a function whose first arguments are pointers to the same nonzero-sized named record. Its fields can be machine integers, booleans and nested named value records. Remaining arguments and ordinary results are scalars. A pointer receiver counts as a root when a method takes additional pointer arguments. A method with only a receiver pointer keeps its existing [receiver contract](modules.md#read-only-pointer-methods).

The model takes one target-width identity per pointer, followed by one initial record per pointer, then the scalar arguments. Zero denotes nil. Matching nonzero identities name a single live cell initialized by the **first** matching record. For example, with identities `7 0 7 9` and records `a b c d`, writing through the third pointer changes the first and third projections. The second projection keeps the nil placeholder `b`. The unused initial value `c` has no effect. Return values precede the final snapshots in pointer order.

Loads freeze their value when the instruction executes. Copying a local link copies the reference to its cell. Subsequent writes through the link remain visible through every alias. Direct stores and straight-line writer helpers preserve completed writes when a later dereference panics. See the [pair contract](../testdata/conformance/m16_memory/verify/Late.lean) and [third-root alias contract](../testdata/conformance/m36_pointers/verify/Fault.lean). Earlier panic-only models with no preceding write retain their output shape. A loop with one natural header carries the live cells across transitions and takes explicit fuel.

The compiler specializes each possible identity partition into the existing typed value IR. Historical pair, map and triple formats retain their wire tags and receipts. The general record schema uses version 44, with the number of roots inferred from the leading identity inputs and recorded under `memory_roots`. Validation checks the ordered partition tests, active cells, alias projections, loop slots and nil placeholders. The same target-dependent IDs flow through the existing evaluator and both Lean translations. The agreement theorem does not prove the Go frontend's choice of cells or addresses. Native differential tests check that choice separately.

Partition count grows quickly. Two, three and four roots give five, fifteen and fifty-two cases. Existing IR depth and work limits bound extraction. Escaping addresses, pointer arithmetic, heterogeneous root types, caller records containing pointers, loop-carried pointer identities, allocation across loop iterations and arbitrary heap graphs remain outside the model. Fresh cells require successful allocation and callers must exclude concurrent access.

## Multi-transition verification

## Feature plan and acceptance criteria

1. **Extraction.** Select methods from one SSA package snapshot. Require a common named value receiver, consistent field schemas and the same state type on return. Reject duplicate or incompatible methods.
2. **Events and observations.** Generate a typed Lean event per method, preserving each payload signature. Carry a returned Boolean as an observation. A state-only return has no observation.
3. **Agreement.** Compare dispatch through executable methods with dispatch through their quoted IR. Include all selected methods in the audit.
4. **Proof workflow.** Generate a preservation lemma with one premise per method. Export the machine, per-method IR hashes and source-linked obligations for proof authors.
5. **Lifecycle proof.** Prove capacity conservation and bounds across arbitrary sequences of Reserve, Commit, Release and Cancel, with a concrete initial state and explicit rejection behavior.
6. **Regression gates.** Compare Go, IR and Lean on mixed histories. Replay on both word sizes. Check malformed selections, standalone export, payload order and a mutation that violates conservation.

## Run the reservation proof

The [Go example](../examples/reservation/state.go) divides a fixed amount of capacity into free, held and used units. Run these commands at the repository root.

```sh
go build -o vergo ./cmd/vergo
methods=State.Reserve,State.Commit,State.Release,State.Cancel
pkg=./examples/reservation
./vergo validate -pkg "$pkg" -machine "$methods"
./vergo obligations -pkg "$pkg" -machine "$methods" -contract "$pkg/Contract.lean"
./vergo check -pkg "$pkg" -machine "$methods" \
  -contract "$pkg/Contract.lean" -proof "$pkg/Proof.lean"
```

Set `GOARCH=386` or `GOARCH=amd64` on the Vergo invocation to select a word width. Build the CLI for the host first. Replace `check` with `emit` to export the entire Lean project as one file. Use `extract` with just the package and machine to inspect the ordered array of IR roots.

| Method | Successful effect | Rejection |
| --- | --- | --- |
| Reserve(n) | Move n free units to held | n exceeds free |
| Commit(n) | Move n held units to used | n exceeds held |
| Release(n) | Move n used units to free | n exceeds used |
| Cancel() | Return all held units to free | Always succeeds, no flag |

The [contract](../examples/reservation/Contract.lean) states exact effects in natural numbers. Each rejected request must return the entire input state unchanged and report false. Zero-sized moves succeed. After **every finite history**, capacity is unchanged and the sum of the three bucket sizes equals it without modular wraparound. Each bucket is therefore bounded by capacity.

The [proof](../examples/reservation/Proof.lean) starts from any valid state. It separately covers an initially empty allocation where all capacity is free. The invariant supplies the upper bounds needed to prove that successful additions fit in a Go word. Checking the sum alone could miss a method that moves units to the wrong bucket. The separate effect theorem checks the direction, amount and return flag for every event at its actual position in the trace.

## Write a machine contract

1. Transitions must be total. Use a single-function contract for a method that can panic. Use `-machine Type.Method,Type.Other` instead of `-func`. This selects the auto profile. Declare each method once, in the order you want the proof premises. Each receives the same supported struct by value and returns that type or a pair of that type and bool. Arguments may differ across methods.
2. Import `Model` and `Trace` in the contract. Open `Machine` for the shared `State` type and the target-width `Word`. Define an invariant on the state. Give it an explicit fixed parameter for any initial quantity that must stay constant.
3. Use `Machine.Event` constructors such as `.on_Reserve n`. The fields follow Go parameter order after the receiver. `Machine.dispatch s e` returns the new state paired with `some true`, `some false` or `none` for a method without a flag. `Machine.step` projects the state. A Boolean return has no built-in success semantics. The contract assigns its meaning.
4. Apply `Machine.preserve` to get one goal per selected method, including each rejection path. The method models live under namespaces such as `Machine.T_Reserve`. Use `Vergo.Trace.invariant` for the final state and `Vergo.Trace.allSteps` for properties of every event. The [trace guide](modules.md) covers the induction pattern.
5. Inspect `obligations` for the generated Lean modules, a preservation site per method and the qualified source sites. These are proof guidance. The audited proposition comes from the supplied contract. Review it for missing properties before accepting a proof.

## Evidence and limits

The package is loaded once per invocation. All methods share the same target, Go type identities and Lean structure declarations. The ordered list determines the combined IR hash. Per-method hashes include transitive callees and allow a reviewer to identify which implementation changed. The source manifest and module digests bind the result to the extracted build and checked Lean code.

The audit checks dispatch agreement for each event, including the optional observation. It combines each method's executable-versus-quoted certificate with case analysis over events. Both dispatchers use the same event mapping. Go extraction, method selection and that mapping remain trusted. Differential tests exercise ordering, observations, mixed payloads and target widths.

The event set is exactly the selected list. Other methods, Go driver logic, initialization code outside the model, concurrent calls, liveness and compiled binaries are outside the theorem. [Record restrictions](modules.md) still apply. A user's Lean contract can be weaker than the example, so a successful check alone gives no universal conservation guarantee.

## Invariants over finite traces

A Go transition can have acyclic control flow even when callers execute it millions of times. Import `Trace` in the Lean contract to reason about repeated calls. Vergo embeds [Trace.lean](../internal/contracts/Trace.lean), hashes it with the other proof inputs and includes it in standalone exports. The generated Go model stays unchanged.

## Check the quota example

```sh
go build -o vergo ./cmd/vergo
./vergo obligations -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean
./vergo check -profile auto -pkg ./examples/records -func State.Step \
  -contract examples/records/Step.lean -proof examples/records/StepProof.lean
```

The [contract](../examples/records/Step.lean) requires both the exact one-call behavior and a theorem for every initial state and list of requests. Each request carries its own policy and cost. The [proof](../examples/records/StepProof.lean) uses the one-call theorem to prove that a Go state and a reference ledger stay in agreement.

The ledger starts with zero spending and zero accepted requests. It decides eligibility using the initial quota and cumulative spending in unbounded natural numbers. It never looks at the Go implementation's intermediate states. After any finite sequence, including any prefix,

- Remaining quota plus cumulative accepted cost equals the starting quota in natural numbers. This rules out underflow and overspending.
- The counter equals its starting value plus the ledger's accepted count modulo the Go word size. Accepting a zero-cost request at the maximum counter value legitimately wraps it to zero.
- The frozen flag equals its starting value.

For example, start with five units and the largest possible counter. An enabled request for five at a limit of five spends the balance and wraps the counter. A request for one fails, then an enabled zero-cost request succeeds. The final balance is zero and the counter is one.

## Reuse the induction lemmas

Import `Model` and `Trace` at the top of the contract. Define a transition of type `S → E → S` that applies `implementation`. Bundle multiple Go arguments into an event, as in the quota example. `Vergo.Trace.run step s events` folds left in list order. The empty list returns the supplied state. `run_append` splits execution at any checkpoint.

For a single-state invariant, a contract can quantify over valid starting states and events. Given a predicate `Valid` and a transition `step`, the proof has this shape.

```lean
-- Contract module
def Contract : Prop :=
  ∀ s, Valid s → ∀ events, Valid (Vergo.Trace.run step s events)

-- Proof module, after proving preserve : ∀ s e, Valid s → Valid (step s e)
theorem proved : Contract := by
  intro s initial events
  exact Vergo.Trace.invariant (I := Valid) initial preserve events
```

For an independent reference model, use `Vergo.Trace.related`. Prove the initial relation, then prove one event preserves the relation for any pair of related states. The two states can have different types. In the quota example this lets Lean keep exact totals beyond Go's machine range.

The theorem concerns finite sequential calls to the extracted model. A Go driver must actually thread the returned state into the next call for the result to apply. Concurrency, the caller's loop implementation and eventual progress require separate arguments.
