// Package price checks how Vergo models arithmetic on floating-point numbers.
package price

import "math"

func Add(x, y float64) float64 { return x + y }
func Sub(x, y float64) float64 { return x - y }
func Mul(x, y float64) float64 { return x * y }
func Div(x, y float64) float64 { return x / y }

func Add32(x, y float32) float32 { return x + y }
func Sub32(x, y float32) float32 { return x - y }
func Mul32(x, y float32) float32 { return x * y }
func Div32(x, y float32) float32 { return x / y }

// Large integers and most numbers with 53 bits have to be rounded.
func Int(n int) float64           { return float64(n) }
func Int64(n int64) float64       { return float64(n) }
func Uint64(n uint64) float64     { return float64(n) }
func Int64to32(n int64) float32   { return float32(n) }
func Uint64to32(n uint64) float32 { return float32(n) }
func Uint8to32(n uint8) float32   { return float32(n) }
func Widen(x float32) float64     { return float64(x) }
func Narrow(x float64) float32    { return float32(x) }

// Discount rounds twice, once for the product and once for the difference.
func Discount(price, rate float64) float64 { return price - price*rate }

// Tenths adds 0.1 three times. The result is not 0.3.
func Tenths() float64 {
	x := 0.1
	return x + x + x
}

// Gap clears the sign of a result.
func Gap(x, y float64) float64 { return math.Abs(x - y) }

type Account struct {
	Balance  float64
	Payments uint8
}

// Pay checks before it subtracts, so the balance does not become negative.
func (a *Account) Pay(amount float64) bool {
	if !(amount > 0 && amount <= a.Balance) {
		return false
	}
	a.Balance -= amount
	a.Payments++
	return true
}

// Share guards against a division by zero.
func Share(part, whole float32) float32 {
	if whole == 0 {
		return 0
	}
	return part / whole * 100
}

// Conversions to integers drop the fraction.
func ToInt(x float64) int         { return int(x) }
func ToInt8(x float64) int8       { return int8(x) }
func ToInt32(x float64) int32     { return int32(x) }
func ToInt64(x float64) int64     { return int64(x) }
func ToUint8(x float64) uint8     { return uint8(x) }
func ToUint32(x float64) uint32   { return uint32(x) }
func ToUint64(x float64) uint64   { return uint64(x) }
func FromFloat32(x float32) int64 { return int64(x) }

// Cents rounds a price that is not negative to the nearest cent.
func Cents(price float64) int64 { return int64(price*100 + 0.5) }

// Convert changes the balance to whole units of another currency.
func (a *Account) Convert(rate float64) { a.Balance = float64(int64(a.Balance * rate)) }

// Whole adds the numbers without their fractions.
func Whole(xs []float64) int {
	n := 0
	for _, x := range xs {
		n += int(x)
	}
	return n
}

// Mean converts before it divides.
func Mean(cents int64, n int32) float64 {
	if n <= 0 {
		return 0
	}
	return float64(cents) / float64(n)
}

// Total depends on the order of the elements.
func Total(xs []float64) float64 {
	sum := 0.0
	for _, x := range xs {
		sum += x
	}
	return sum
}

// Rejected operations.

// SumBits shows which NaN a sum returns. That depends on the processor.
func SumBits(x, y float64) uint64 { return math.Float64bits(x + y) }

// Negative reads the sign of a NaN.
func Negative(x, y float64) bool { return math.Signbit(x * y) }

// Shared shows the bits of a sum through a call.
func Shared(x, y float64) uint64 { return math.Float64bits(Add(x, y)) }
