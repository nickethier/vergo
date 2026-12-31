# Capacity checks on uint64

`Fits` reports whether `used+requested` stays within `capacity`. `FitsWrap` is
the wrapping version of the same check. `Grant` returns how much of a request
fits. `Quot` divides two `uint64` values.

## The bug

`FitsWrap` adds before it compares. A large request wraps the sum and looks as
if it fits.

## The contract

[`Fits.json`](Fits.json) says that a request succeeds exactly when the total
before any wraparound fits. [`Quot.lean`](Quot.lean) is the contract for
division.

## Run

From the repository root, after `go build -o ./vergo ./cmd/vergo`:

```sh
./vergo witness -pkg ./examples/scalars -func FitsWrap \
  -contract examples/scalars/Fits.json -input 100,90,18446744073709551615

./vergo check -pkg ./examples/scalars -func Fits \
  -contract examples/scalars/Fits.json -proof examples/scalars/Fits.proof
```

## Expected outcome

`witness` reports `model_refuted` for that input. `check` reports
`model_proved` for `Fits`. The [examples guide](../../docs/examples.md#check-one-function-against-a-contract)
walks through the same commands.
