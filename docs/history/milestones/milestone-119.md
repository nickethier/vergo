# Milestone 119 — Byte readers and error formatting
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m119_readers/probes.go) · [Rejected functions](../../../testdata/conformance/m119_readers/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m119_readers/verify/) · [Conformance suite](../../../testdata/conformance/m119_readers/suite.yaml) · [Pointers in fields](../../../internal/core/owned_fields.go) · [Interface parameters](../../../internal/core/revealed.go) · [io.ReadAll](../../../internal/core/read_all.go) · [Unknown arguments](../../../internal/core/printing.go) · [Comparison with Go](../../../internal/hunt/testdata/readers/a.go)

```go
type Decoder struct {
	in   io.ByteReader
	Read int
	Err  error
}

func (d *Decoder) Byte() byte {
	if d.Err != nil {
		return 0
	}
	b, err := d.in.ReadByte()
	if err != nil {
		d.Err = ErrShort
		return 0
	}
	d.Read++
	return b
}

func Pair(data []byte) (uint16, error) {
	d := NewDecoder(bytes.NewReader(data))
	hi := d.Byte()
	lo := d.Byte()
	return uint16(hi)<<8 | uint16(lo), d.Err
}

func Encode(v any) (byte, error) {
	switch v := v.(type) {
	case bool:
		if v {
			return 1, nil
		}
		return 0, nil
	case byte:
		return v, nil
	}
	return 0, fmt.Errorf("cannot encode a %T", v)
}
```

Vergo rejected both `Pair` and `Encode`. Most parsers and encoders look like one of them. A decoder keeps a pointer to its reader, often behind an interface, and it keeps its first error. An encoder names the type that it cannot use.

## What the proofs establish

* **Pair** returns the two bytes in order. A shorter message gives an error, never a panic.
* **Split** returns the first byte and all bytes after it.
* **Encode** gives an error for every value that is not a bool or a byte.
* **Flag** passes a reader through an `io.ByteReader` parameter.

The contracts cover linux/386 and linux/amd64.

## The model

**A pointer in a field.** Vergo rewrites a copy of the package in which the field holds the struct itself, so `in io.ByteReader` becomes `in bytes.Reader`. The pointer methods then change [a struct in a field](milestone-97.md). Vergo does this only if the function has no other model, and only if nothing else can have the pointer.

**An interface parameter.** In `readKind(bytes.NewReader(data))`, the parameter `r io.Reader` always holds a `*bytes.Reader`. The copy declares it with that type. A type assertion such as `r.(io.ByteReader)` then has a known answer, and the copy has only the branch that Go takes.

**Errors in a decoder.** A method can set a field of type `error` in its receiver. Before, a function could either ask [which error it has](milestone-100.md) or change its receiver.

**io.ReadAll** on a `bytes.Reader` or a `strings.Reader` returns the bytes that are left, and moves the reader to the end.

**Error messages.** `fmt.Errorf` and `panic` messages accept a value of an interface type, and a list that the function passes on, as in `fmt.Errorf(format, args...)`.

**Wide bounds.** On a 32-bit target, a slice bound or a size in `make` can now have a type wider than `int`, as in the source of `bytes.Reader`. A bound that is too large for an `int` becomes a negative one, so both panic.

## Why this is sound

* **Two structs never share a reader.** With the reader copied into the field, a read through one name would not move the other. So the pointer has to come from a new struct and go nowhere else. Vergo rejects `Shared`, `Copied` and `Kept`.
* **The two readers are Go's own.** Vergo models `io.ReadAll` only for these two types, and only if the source of their `Read` method is the one that it knows. It gives up on another version of Go that changes it.
* **A package variable can hide a type of the original package.** The copy has types of its own. With `var ErrCode error = codeError{3}`, the assertion `ErrCode.(codeError)` would fail in the copy. So Vergo makes no copy for a function that reads such a variable. Errors from `errors.New` and `fmt.Errorf` are fine, unless they wrap such a value.
* **A list of arguments can hide an error.** `fmt.Errorf(format, args...)` with `%w` in the format wraps an error that Vergo cannot see. It rejects code that then asks about that error.

## What Vergo assumes

Vergo's owner approved two assumptions. Reports show each one only where a proof uses it.

* `io.ReadAll` returns every byte that a `bytes.Reader` or `strings.Reader` has left, and no error. The model is compared with compiled Go.
* Printing a value that Vergo cannot see returns and changes nothing. The value can have a `String`, `Error`, `GoString` or `Format` method of its own. `%T` calls none of these, so `Encode` does not need the assumption. If Vergo can see a method that changes something, as in `Loud`, it rejects the function.

## A wrong model

This work found a wrong model in v0.2.0 and v0.3.0. It needs three things: a function that returns one pointer to a new struct, a call of it inside a loop or after one, and a later loop that reads or changes the struct. The model then gave the later loop an older struct:

```go
for _, x := range xs {
	c := newCounted(x)
	for range 2 {
		sum += c.next() // in the model, c had the first x
	}
}
```

One loop before the call and one after it are enough, and the later loop need not change the struct. Constructors that return a struct value or several results, struct literals, and calls that return slices, maps, texts or functions were right. [Functions with each kind of result](../../../internal/hunt/testdata/results/a.go) are now compared with Go every night.

Vergo could prove a false rule about such a function. Both the translation and the check of the serialized model now start from the new struct. [The hunt for wrong models](../../testing-and-ci.md#hunt-for-wrong-models) has the smallest functions, and now writes constructors inside loops and between them.

## Model boundary

| Probe | Use |
|---|---|
| Fill, Exactly | Reading into a buffer, as `r.Read(buf)` and `io.ReadFull` do |
| Shared, Copied, Kept | A reader that two names lead to |
| Either | A reader of one of two types |
| File | `io.ReadAll` on a reader from outside |
| Loud | Printing a value whose own method changes a variable |
| Wrapped | A question about an error in a list of arguments |
| TypeName | `fmt.Sprintf("%T", v)` as a text |

`Decoder.Byte` on its own has no known reader, so a rule should call a function that makes the decoder.

## Effect on the benchmarks

The [rules benchmark](../../rule-coverage.md) gains eleven rules about [scanned labels](../../../testdata/rules/shop/parcels.go). Vergo proves nine. It finds a failing input for the one that is false on purpose. `RuleLabelRoundTrip` is not proved yet, because the proof has to put a number together from its two bytes.

## Checks

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run 'TestReader|TestWideBounds'
go test -count=1 ./cmd/vergo -run 'TestConformance/m119'
go run ./internal/hunt -dir internal/hunt/testdata/readers
```

`internal/hunt/testdata` has about 90 functions about readers, readers in fields and messages. Many try to share a reader or to change a value while it is printed. The hunt compares every accepted one with compiled Go, on 386 and amd64, and Lean runs them every night.
