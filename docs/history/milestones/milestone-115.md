# Milestone 115 — Structs with fields that have no model
Historical, not current behavior.

[Skipped fields](../../../internal/core/skipped_fields.go) · [Values that only go into them](../../../internal/core/ignored_values.go) · [Test functions](../../../internal/core/testdata/unmodeled/unmodeled.go) · [Rejected functions](../../../internal/core/testdata/unmodeled/rejected.go) · [Comparison with Go](../../../internal/core/unmodeled_fields_test.go) · [True and false rules](../../../cmd/vergo/prove_unmodeled_test.go) · [Benchmark rules](../../../testdata/rules/shop/couriers_test.go)

Most structs of a service hold something that Vergo does not model: a context, a logger, a hook, a channel, or data of type `any`. Vergo accepted such a struct only if nothing interesting was ever stored in those fields. Now code can store and copy them freely, and only code that reads one is rejected:

```go
type Bundle struct {
	To    string
	Grams int
	Label any
}

type Van struct {
	ctx     context.Context
	log     *slog.Logger
	onStop  func(Bundle)
	byHouse map[string]Bundle
	limit   int
}

func NewVan(ctx context.Context, log *slog.Logger, limit int, onStop func(Bundle)) *Van {
	if ctx == nil {
		ctx = context.Background()
	}
	return &Van{ctx: ctx, log: log, onStop: onStop, byHouse: map[string]Bundle{}, limit: limit}
}

func (v *Van) Load(b Bundle) error {
	if _, ok := v.byHouse[b.To]; ok {
		return ErrTwice
	}
	v.byHouse[b.To] = b
	return nil
}
```

The guide says [what works](../../modules.md#fields-without-a-model).

## What changed

- **Any value can be stored.** Vergo still evaluates the value, because that can panic, and then leaves it out.
- **Arguments that only end up in such a field are left out.** The model of the function gets a constant in their place. This includes a test such as `if log == nil { log = quiet{} }`, which chooses between two of them.
- **Lists and maps can hold such structs.** Every element loses the same fields. Before, one field without a model made the whole list a field without a model.
- **A method that writes its receiver can return one of several known errors**, beside maps and lists that it changes.
- **Functional options.** A struct whose only field is a function, as in `type Option struct{ apply func(*Server) }`, counts as that function. [Milestone 116](milestone-116.md) extends this to structs with more fields. An option can keep `nil`, an interface or a pointer, and it may set nothing but a skipped field, as `WithLogger(l)` does.

## Why this is sound

The rule of [milestone 46](milestone-46.md) is unchanged: a skipped field is missing from the model by its type, everywhere in the checked code. So code that reads it, compares the struct or converts it to an interface cannot be written down in the model, and Vergo rejects it, once while it translates and once more when it validates the result. Whatever is stored can then not change a result.

Two things could still go wrong, and Vergo checks both. Making the stored value could panic or change something, so only values whose making has no effect are left out. And someone could call a stored function, which would change a variable that it captured. Reading the field is an error, so nothing in the checked code can call it. Where the code calls outside code, which could do so, Vergo keeps the stricter rules from before.

There is no new assumption. Reports list the fields under `skipped_fields`, as before.

## Model boundary

| Go code | Why |
|---|---|
| `e.Meta == nil`, `a == b`, `slices.Contains(es, e)` | The result depends on a skipped field |
| `s.hook()` on a struct that the code made | The function is in a skipped field |
| `*p = e`, `copy(out, es)` and arrays of such structs | No model yet |
| `WithHook(f)` as a functional option | An option cannot keep a function yet |
| `type Tree struct{ Kids []Tree; Meta any }` | [Trees](milestone-109.md) can have pointers and simple values only |
| `slog.StringValue(s) == slog.StringValue(t)` | `slog.Value` stores a string as an unsafe pointer |

## Checks

The oracle compares compiled Go functions with fresh and JSON-restored evaluation, then with executable and interpreted Lean, on linux/386 and linux/amd64. The [hunt for wrong models](../../testing-and-ci.md) has a new family of random code, `parts`, with lists, maps, constructors, options and errors around such structs. It found no difference. Each false rule in the tests fails for one input only, and Lean has to reject it.

With Lean 4.22.0 and Go 1.26.12 or 1.27.5 on PATH, run

```sh
go test -count=1 ./internal/core -run TestUnmodeled
go test -count=1 ./cmd/vergo -run TestUnmodeledFieldRules
go run ./internal/hunt -time 5m
```
