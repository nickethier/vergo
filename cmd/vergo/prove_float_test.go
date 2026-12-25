package main

import "testing"

// Each false rule leaves out a condition that a true one has, or expects a
// result that is not rounded.
const floatSource = `package pay

import "math"

func HalfOff(price float64) float64         { return price * 0.5 }
func SalePrice(price, rate float64) float64 { return price - price*rate }
func WithTax(price, rate float64) float64   { return price + price*rate }
func Gap(x, y float64) float64              { return math.Abs(x - y) }
func Middle(x, y float64) float64           { return (x + y) / 2 }
func Fahrenheit(c float64) float64          { return c*9/5 + 32 }
func Near(x, y, tolerance float32) bool     { return x < y && y-x > tolerance }

type Cart struct {
	Total float64
	Items int
}

func (c *Cart) Add(price, quantity float64) {
	if price < 0 || quantity < 0 {
		return
	}
	c.Total += price * quantity
	c.Items++
}

func (c *Cart) Pay(amount float64) bool {
	if !(amount >= 0 && amount <= c.Total) {
		return false
	}
	c.Total -= amount
	return true
}
`

const floatTests = `package pay

func RuleHalfOff(p float64) bool { return !(p >= 0) || HalfOff(p) <= p && HalfOff(p) >= 0 }
func RuleSalePrice(p, r float64) bool {
	s := SalePrice(p, r)
	return !(p >= 0 && p < 1e9 && r >= 0 && r <= 1) || s >= 0 && s <= p
}
func RuleWithTax(p, r float64) bool { return !(p >= 0 && r >= 0 && p < 1e9 && r < 1) || WithTax(p, r) >= p }
func RuleProduct(p, q float64) bool { return !(p >= 0 && p < 1e6 && q >= 0 && q < 1000) || p*q <= 1e9 }
func RuleProductOrder(a, b, c float64) bool {
	return !(a <= b && c >= 0 && c < 100 && a > -100 && b < 100) || a*c <= b*c
}
func RuleQuotient(a, b float64) bool { return !(a >= 0 && a <= b && b > 0 && b < 1e300) || a/b <= 1 }
func RuleSumOrder(a, b float64) bool { return a+b != a+b || a+b == b+a }
func RuleDifference(a, b float32) bool { return !(a < b) || b-a > 0 }
func RuleNear(a, b, t float32) bool    { return !Near(a, b, t) || a != b }
func RuleGap(a, b float64) bool {
	if !(a > -1e9 && a < 1e9 && b > -1e9 && b < 1e9) {
		return true
	}
	return Gap(a, b) == Gap(b, a) && Gap(a, b) >= 0
}
func RuleMiddle(a, b float64) bool { return !(a >= 0 && a <= b && b < 1e9) || Middle(a, b) >= 0 }
func RuleFahrenheit(c float64) bool {
	return !(c >= 0 && c <= 100) || Fahrenheit(c) >= 32 && Fahrenheit(c) <= 212
}
func RuleCartAdd(c Cart, p, q float64) bool {
	before := c.Total
	c.Add(p, q)
	return !(before >= 0 && before < 1e12 && p < 1e6 && q < 1e6) || c.Total >= before
}
func RuleCartPay(c Cart, x float64) bool {
	return !(c.Total >= 0 && c.Total < 1e12) || !c.Pay(x) || c.Total >= 0
}

func RuleFalseHalfOffNaN(p float64) bool   { return HalfOff(p) <= p || p < 0 }
func RuleFalseHalfOffLess(p float64) bool  { return !(p > 0) || HalfOff(p) < p }
func RuleFalseSaleInfinite(p, r float64) bool {
	return !(p >= 0 && r >= 0 && r <= 1) || SalePrice(p, r) >= 0
}
func RuleFalseSaleLess(p, r float64) bool {
	return !(p > 0 && p < 1e9 && r > 0 && r <= 1) || SalePrice(p, r) < p
}
func RuleFalseBack(a, b float64) bool {
	return !(a >= 0 && a < 100 && b >= 0 && b < 100) || a+b-b == a
}
func RuleFalseSumsGroup(a, b, c float32) bool {
	return !(a >= 0 && a < 1 && b >= 0 && b < 1 && c >= 0 && c < 1) || (a+b)+c == a+(b+c)
}
func RuleFalseProductZero(a, b float64) bool { return !(a > 0 && b > 0) || a*b > 0 }
func RuleFalseMinusZero(a float64) bool      { return !(a == 0) || 1/a > 0 }
func RuleFalseCartPay(c Cart, x float64) bool {
	return !(c.Total >= 0) || !c.Pay(x) || c.Total >= 0
}
`

func TestFloatRules(t *testing.T) {
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOAMD64", "v1")
	proveRules(t, floatSource, floatTests, 23)
}

const convertSource = `package pay

func Percent(part, whole int) float64 { return float64(part) / float64(whole) * 100 }
func Dollars(cents int64) float64     { return float64(cents) / 100 }
func Average(sum float32, n uint8) float32 {
	if n == 0 {
		return 0
	}
	return sum / float32(n)
}
func Widen(x float32) float64  { return float64(x) }
func Narrow(x float64) float32 { return float32(x) }
func HalfNarrow(x float32) float32 { return float32(float64(x) * 0.5) }

type Order struct {
	Cents    int64
	Quantity int32
	Rate     float32
}

func (o Order) Total() float64 { return float64(o.Cents) * float64(o.Quantity) / 100 }
func (o Order) Tax() float64   { return o.Total() * float64(o.Rate) }
func Score(hits, misses uint32) float32 {
	if hits+misses == 0 {
		return 0
	}
	return float32(hits) / float32(uint64(hits)+uint64(misses))
}
func Fraction(done, total int) float64 {
	if total <= 0 || done > total {
		return 1
	}
	return float64(done) / float64(total)
}
`

const convertTests = `package pay

func RulePercent(a, b int) bool {
	return !(a >= 0 && a <= b && b > 0) || Percent(a, b) >= 0 && Percent(a, b) <= 100
}
func RuleDollars(c int64) bool          { return Dollars(c) >= 0 == (c >= 0) }
func RuleDollarsOrder(c, d int64) bool  { return !(c <= d) || Dollars(c) <= Dollars(d) }
func RuleDollarsMost(c int64) bool      { return !(c <= 5000) || Dollars(c) <= 50 }
func RuleAverage(s float32, n uint8) bool { return !(s >= 0 && s < 1e6) || Average(s, n) >= 0 && Average(s, n) <= s }
func RuleWiden(x, y float32) bool       { return !(x <= y) || Widen(x) <= Widen(y) }
func RuleNarrow(x, y float64) bool      { return !(x <= y) || Narrow(x) <= Narrow(y) }
func RuleNarrowMost(x float64) bool     { return !(x >= 0 && x <= 10) || Narrow(x) <= 10 && Narrow(x) >= 0 }
func RuleHalfNarrow(x float32) bool     { return !(x >= 0 && x <= 100) || HalfNarrow(x) >= 0 && HalfNarrow(x) <= 50 }


func RuleTotal(o Order) bool { return !(o.Cents >= 0 && o.Quantity >= 0) || o.Total() >= 0 }
func RuleTax(o Order) bool {
	return !(o.Cents >= 0 && o.Quantity >= 0 && o.Rate >= 0 && o.Rate <= 0.25) || o.Tax() >= 0 && o.Tax() <= o.Total()
}
func RuleScore(h, m uint32) bool     { return Score(h, m) >= 0 && Score(h, m) <= 1 }
func RuleFraction(d, t int) bool     { return Fraction(d, t) <= 1 }
func RuleFractionNone(t int) bool    { return t <= 0 || Fraction(0, t) == 0 }

func RuleFalsePercentZero(a, b int) bool { return !(a >= 0 && a <= b) || Percent(a, b) >= 0 }
func RuleFalseDollarsLess(c, d int64) bool { return !(c < d) || Dollars(c) < Dollars(d) }
func RuleFalseNarrow(x, y float64) bool  { return !(x < y) || Narrow(x) < Narrow(y) }
func RuleFalseNarrowFinite(x float64) bool { return !(x > 0 && x < 1e300) || Narrow(x) < 1e30 }
func RuleFalseNarrowPositive(x float64) bool { return !(x > 0) || Narrow(x) > 0 }
`

func TestConversionRules(t *testing.T) {
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOAMD64", "v1")
	proveRules(t, convertSource, convertTests, 19)
}

const truncateSource = `package pay

func Discounted(cents uint32) uint32 { return uint32(float64(cents) * 0.9) }
func Cents(price float64) int64      { return int64(price*100 + 0.5) }
func Round(x float64) int            { return int(x) }
func Percent(done, total int) int {
	if total <= 0 || done < 0 || done > total {
		return 0
	}
	return int(float64(done) / float64(total) * 100)
}
func Bucket(x float32) uint8 { return uint8(x * 255) }

type Timer struct{ Seconds float64 }

func (t Timer) Millis() int64 { return int64(t.Seconds * 1000) }
`

const truncateTests = `package pay

func RuleDiscounted(cents uint32) bool { return Discounted(cents) <= cents }
func RuleCents(p float64) bool         { return !(p >= 0 && p < 1e9) || Cents(p) >= 0 }
func RuleCentsOrder(p, q float64) bool { return !(p >= 0 && p <= q && q < 1e9) || Cents(p) <= Cents(q) }
func RuleRoundTrip(n int32) bool       { return Round(float64(n)) == int(n) }
func RuleRoundRange(x float64) bool    { return !(x > -10 && x < 10) || Round(x) >= -9 && Round(x) <= 9 }
func RulePercent(d, t int) bool        { return Percent(d, t) >= 0 && Percent(d, t) <= 100 }
func RuleBucket(x float32) bool        { return !(x >= 0 && x <= 1) || Bucket(x) <= 255 }
func RuleMillis(t Timer) bool          { return !(t.Seconds >= 0 && t.Seconds < 1e6) || t.Millis() >= 0 }

func RuleFalseCents(p float64) bool      { return !(p >= 0) || Cents(p) >= 0 }
func RuleFalseRoundTrip(n int) bool      { return Round(float64(n)) == n }
func RuleFalseRoundRange(x float64) bool { return !(x > -10 && x < 10) || Round(x) <= 8 }
func RuleFalseCentsOrder(p, q float64) bool {
	return !(p >= 0 && p < q && q < 1e9) || Cents(p) < Cents(q)
}
`

func TestTruncationRules(t *testing.T) {
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOAMD64", "v1")
	proveRules(t, truncateSource, truncateTests, 12)
}
