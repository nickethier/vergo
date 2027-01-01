# Milestone 126 — Support binary readers and parsers
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m126_parsers/probes.go) · [Rejected functions](../../../testdata/conformance/m126_parsers/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m126_parsers/verify/) · [Conformance suite](../../../testdata/conformance/m126_parsers/suite.yaml) · [The rewrite](../../../internal/core/handed_back.go) · [Readers](../../../internal/core/handed_back_readers.go) · [Memory of slices](../../../internal/core/handed_back_owned.go) · Comparison with Go: [parsers](../../../internal/hunt/testdata/parsers/a.go), [cursors](../../../internal/hunt/testdata/cursors/a.go), [two names](../../../internal/hunt/testdata/aliases/a.go)

```go
func readSize(r io.Reader) (uint32, error) {
	var b [4]byte
	if _, err := io.ReadFull(r, b[:]); err != nil {
		return 0, ErrShort
	}
	return binary.BigEndian.Uint32(b[:]), nil
}

func (c *Cursor) take(n int) []byte {
	if c.Err != nil || n > len(c.data)-c.pos {
		c.Err = ErrShort
		return nil
	}
	b := c.data[c.pos : c.pos+n]
	c.pos += n
	return b
}
```

Vergo rejected every function that calls one of these. A parser changes things that belong to its caller: the position of a reader, a buffer that a call fills, or the error that a cursor keeps. Such changes also pass through several calls.

## What the proofs establish

* **Size** returns the first four bytes as a number and how many bytes follow. A shorter message gives an error.
* **Head** returns at most `n` bytes, and never an error.
* **Read** fills a struct from its bytes, in the order of its fields and with the sign of `Y`.
* **Sum** reads two bytes through a cursor, which keeps its first error.
* **Join** writes two texts, each with its length before it.

The contracts cover linux/386 and linux/amd64.

## The model

**Changes come back as results.** Vergo writes the function and everything it calls again as Go code. A reader, a changed struct or a buffer goes in as a value, and the call hands it back as one more result:

```go
func readSize(r reader) (reader, uint32, error)
```

Go's type checker checks the new code, and Vergo translates it like any other package. It does this only if the function has no other model, so the models of functions that it accepted before stay the same.

**Reads into a buffer.** `r.Read(buf)`, `io.ReadFull`, `copy`, `binary.BigEndian.PutUint16` and a helper that writes to its slice argument all give the buffer a new value.

**Buffers of a rule.** An encoder writes at an offset into a buffer that it gets, and a rule about it usually takes that buffer as an input:

```go
func RuleShelfReadsBack(shelf uint16, buf []byte, off int) bool {
	if off < 0 || off > len(buf) {
		return true
	}
	end, err := PutShelf(shelf, buf, off)
	if err != nil {
		return off+2 > len(buf)
	}
	got, next, err := ReadShelf(buf, off)
	return err == nil && got == shelf && next == end
}
```

Nobody looks at the inputs of a rule when it is done, so the new code of the rule works on a list of its own.

**Limits.** `io.LimitReader(r, n)` works with each of these reads and with `io.ReadAll`.

**Known readers.** In `r.(io.ByteReader)`, the type of the reader is known through any number of calls, so only the branch that Go takes stays.

**binary.Read** reads a number, a Boolean, or a struct of these.

## Why this is sound

* **One name at a time.** The new code does what the old code did if each struct and each buffer that changes has one name while it changes. Vergo rejects a call that gets a changed struct twice, as in `both(&c, &c)`, and a call that can also reach the changed struct through another argument.
* **A buffer has its memory for itself.** A call can fill a slice only if no other slice uses its memory. Vergo follows this through fields, results and loops. It rejects `Alias` and `Twice`.
* **A rule's buffer is the only way to its memory.** Vergo looks at the types of all inputs. It rejects a rule that writes to a slice if another input could share memory with it: a slice or a pointer with the same elements, also inside other types, an interface, or a function.
* **The order of calls stays.** Go leaves open whether `int(c.byte()) + c.pos` reads the position before the call or after it. Vergo rejects `Order`.
* **The library is the one that Vergo knows.** The short forms of `io.ReadFull` and of `binary.Read` for numbers apply only if their source is the known text. Vergo gives up on a Go version that changes it.

Random functions with cursors and buffers are part of [the hunt for wrong models](../../testing-and-ci.md#hunt-for-wrong-models). It found three wrong models while this was written. None was in a release, and their functions are now compared with Go every night.

## What Vergo assumes

Vergo's owner approved two assumptions. Reports show each one only where a proof uses it.

* `io.ReadAll(io.LimitReader(r, n))` on a `bytes.Reader` or a `strings.Reader` returns the next `n` bytes, or all that are left, and no error.
* `binary.Read` for a struct reads its fields in order. Go finds the fields when the program runs, and Vergo does not translate that. Numbers do not need this assumption.

Compiled Go is compared with both.

## Model boundary

| Probe | Use |
|---|---|
| Alias, Twice | A buffer or a list that two slices share |
| Order | A field next to a call that changes it |
| Unknown | `binary.Read` with a byte order from the caller |
| List | `binary.Read` into a slice |
| Buffered | `bufio.Reader` |
| Stream | A reader from outside |
| Reverse | A function that changes a slice of its caller, on its own |

`binary.Write` has no model yet either. Vergo runs a rule about a parser [step by step](milestone-123.md), and it knows the lengths of lists that are put together from bytes and that a number survives being written as bytes and read again. It goes past a loop, such as one that calculates a checksum, with any result of it. Before that, a [library for readers](../../../cmd/vergo/rule_readers.lean) finds out for each function that gets a reader how far it moves the position, how long its results are, and what it does to an error that a struct keeps. It does the same for each pass of a loop, and for a struct of the package itself that holds a list and a position. The code after a call then uses only these facts.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains five rules about [tags](../../../testdata/rules/shop/tags.go) that a function writes into a buffer. Vergo proves the four true ones and finds a failing input for the fifth. A number that is read back from a buffer of nearly 2^63 bytes would be wrong, because `off+2` wraps around, so these proofs use the [assumption about the length of slices](milestone-131.md).

It also gains eleven rules about [manifests](../../../testdata/rules/shop/manifests.go). Vergo proves ten of them. It finds a failing input for the one that is false on purpose. Ten more rules are about parsers of [log records](../../../testdata/rules/shop/examples/logrecords/logrecords_test.go), [accounts](../../../testdata/rules/shop/examples/decoding/decoding_test.go), a [handshake](../../../testdata/rules/shop/examples/handshakes/handshakes_test.go) and a file of [chunks](../../../testdata/rules/shop/examples/chunks/chunks_test.go). Vergo proves nine. The tenth is false, but only for a file with two heads, and Vergo finds no failing input.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestParser
go test -count=1 ./cmd/vergo -run 'TestConformance/m126'
go test -count=1 ./cmd/vergo -run 'TestMessageStepRules|TestReaderSummaryRules|TestWrongReaderSummaryRules'
go test -count=1 ./internal/hunt -run 'TestPackages/(parsers|cursors|aliases)'
```
