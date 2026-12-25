package price

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand/v2"
	"slices"
	"strconv"
	"testing"
)

// Bits hold floating-point numbers as Go stores them.
type row struct {
	Name    string
	In, Out []uint64
}

var edges = []uint64{
	0, 1 << 63, // 0 and -0
	1, 1<<63 | 1, 3, // the smallest numbers
	1<<52 - 1, 1 << 52, 1<<52 + 1, // subnormal and normal
	math.Float64bits(1), math.Float64bits(1) - 1, math.Float64bits(1) + 1, math.Float64bits(-1), math.Float64bits(3),
	math.Float64bits(1 << 53), math.Float64bits(0x1p-53), math.Float64bits(0x1p-537),
	math.Float64bits(math.MaxFloat64), math.Float64bits(-math.MaxFloat64),
	math.Float64bits(math.Inf(1)), math.Float64bits(math.Inf(-1)),
	0x7ff0000000000001, 0xffffffffffffffff, // NaNs
}

var edges32 = []uint32{
	0, 1 << 31, 1, 1<<31 | 1, 3, 1<<23 - 1, 1 << 23, 1<<23 + 1,
	math.Float32bits(1), math.Float32bits(1) - 1, math.Float32bits(1) + 1, math.Float32bits(-1), math.Float32bits(3),
	math.Float32bits(1 << 24), math.Float32bits(0x1p-24), math.Float32bits(0x1p-75),
	math.Float32bits(math.MaxFloat32), 1<<31 | math.Float32bits(math.MaxFloat32),
	0x7f800000, 0xff800000, 0x7f800001, 0xffffffff,
}

func show(name string, in []uint64, out ...uint64) {
	data, err := json.Marshal(row{name, in, out})
	if err != nil {
		panic(err)
	}
	fmt.Printf("arithmetic/%d %s\n", strconv.IntSize, data)
}

func word(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

// near returns a number whose exponent is close to that of x, so that sums
// round and cancel.
func near(r *rand.Rand, x uint64) uint64 {
	exponent := (x>>52 + uint64(r.IntN(9)) - 4) & 0x7ff
	return r.Uint64()&(1<<63|1<<52-1) | exponent<<52
}

func near32(r *rand.Rand, x uint32) uint32 {
	exponent := (x>>23 + uint32(r.IntN(9)) - 4) & 0xff
	return r.Uint32()&(1<<31|1<<23-1) | exponent<<23
}

// TestNativeArithmetic prints compiled Go observations for the differential
// test in internal/core.
func TestNativeArithmetic(t *testing.T) {
	r := rand.New(rand.NewPCG(1, 2))
	var pairs [][2]uint64
	var pairs32 [][2]uint32
	for i := range edges {
		for j := range edges {
			pairs = append(pairs, [2]uint64{edges[i], edges[j]})
			pairs32 = append(pairs32, [2]uint32{edges32[i], edges32[j]})
		}
	}
	for i := range 200 {
		a, b, a32, b32 := r.Uint64(), r.Uint64(), r.Uint32(), r.Uint32()
		if i%2 == 0 {
			b, b32 = near(r, a), near32(r, a32)
		}
		pairs, pairs32 = append(pairs, [2]uint64{a, b}), append(pairs32, [2]uint32{a32, b32})
	}
	for i, p := range pairs {
		x, y := math.Float64frombits(p[0]), math.Float64frombits(p[1])
		show("Add", p[:], math.Float64bits(Add(x, y)))
		show("Sub", p[:], math.Float64bits(Sub(x, y)))
		show("Mul", p[:], math.Float64bits(Mul(x, y)))
		show("Div", p[:], math.Float64bits(Div(x, y)))
		if i%6 == 0 {
			show("Discount", p[:], math.Float64bits(Discount(x, y)))
			show("Gap", p[:], math.Float64bits(Gap(x, y)))
			a := Account{x, 255}
			paid := a.Pay(y)
			show("Account.Pay", []uint64{p[0], 255, p[1]}, word(paid), math.Float64bits(a.Balance), uint64(a.Payments))
			show("Total", []uint64{p[0], p[1], p[0]}, math.Float64bits(Total([]float64{x, y, x})))
		}
	}
	for i, p := range pairs32 {
		x, y := math.Float32frombits(p[0]), math.Float32frombits(p[1])
		in := []uint64{uint64(p[0]), uint64(p[1])}
		show("Add32", in, uint64(math.Float32bits(Add32(x, y))))
		show("Sub32", in, uint64(math.Float32bits(Sub32(x, y))))
		show("Mul32", in, uint64(math.Float32bits(Mul32(x, y))))
		show("Div32", in, uint64(math.Float32bits(Div32(x, y))))
		if i%6 == 0 {
			show("Share", in, uint64(math.Float32bits(Share(x, y))))
		}
	}
	ints := []uint64{0, 1, 2, 3, 255, 1<<24 - 1, 1 << 24, 1<<24 + 1, 1<<24 + 2, 1<<24 + 3, 1<<31 - 1, 1 << 31, 1<<32 - 1,
		1<<53 - 1, 1 << 53, 1<<53 + 1, 1<<53 + 2, 1<<53 + 3, 1<<54 + 2, 1<<54 + 6, 1<<63 - 1, 1 << 63, 1<<63 + 1, 1<<63 + 1<<10, 1<<63 + 1<<10 + 1,
		1<<63 + 1<<39, 1<<63 + 1<<39 + 1, 1<<53 + 1<<29, 1<<53 + 1<<29 + 1, 1<<64 - 1, 1<<64 - 1<<10, 1<<64 - 1<<10 - 1}
	ints = append(ints, 129565152895264) // not rounded to the nearest float32 on 386
	for i := range 60 {
		ints = append(ints, r.Uint64()>>i)
	}
	for _, n := range ints {
		for _, n := range []uint64{n, -n} {
			show("Int", []uint64{uint64(int(n))}, math.Float64bits(Int(int(n))))
			show("Int64", []uint64{n}, math.Float64bits(Int64(int64(n))))
			show("Uint64", []uint64{n}, math.Float64bits(Uint64(n)))
			show("Int64to32", []uint64{n}, uint64(math.Float32bits(Int64to32(int64(n)))))
			show("Uint64to32", []uint64{n}, uint64(math.Float32bits(Uint64to32(n))))
			show("Mean", []uint64{n, uint64(int32(n >> 7))}, math.Float64bits(Mean(int64(n), int32(n>>7))))
		}
		show("Uint8to32", []uint64{n & 255}, uint64(math.Float32bits(Uint8to32(uint8(n)))))
	}
	halfway := math.Float64bits(1 + 0x1p-24) // between two float32 numbers
	for _, x := range append([]uint64{halfway, halfway - 1, halfway + 1, math.Float64bits(1 + 0x3p-24), math.Float64bits(math.MaxFloat32),
		math.Float64bits(math.MaxFloat32 + 0x1p103), math.Float64bits(math.MaxFloat32+0x1p103) - 1, math.Float64bits(0x1p-149),
		math.Float64bits(0x1p-150), math.Float64bits(0x1p-150) + 1, math.Float64bits(0x3p-150), math.Float64bits(0x1.fffffep-127)}, edges...) {
		for _, x := range []uint64{x, x ^ 1<<63} {
			show("Narrow", []uint64{x}, uint64(math.Float32bits(Narrow(math.Float64frombits(x)))))
		}
	}
	for range 100 {
		x := math.Float64bits(float64(math.Float32frombits(r.Uint32()))) ^ r.Uint64()>>32 // in the range of float32
		show("Narrow", []uint64{x}, uint64(math.Float32bits(Narrow(math.Float64frombits(x)))))
		y := r.Uint32()
		show("Widen", []uint64{uint64(y)}, math.Float64bits(Widen(math.Float32frombits(y))))
	}
	for _, y := range edges32 {
		show("Widen", []uint64{uint64(y)}, math.Float64bits(Widen(math.Float32frombits(y))))
	}
	show("Tenths", nil, math.Float64bits(Tenths()))
	show("Total", nil, math.Float64bits(Total(nil)))
}

// truncated prints one observation, for a type with the numbers from lo
// up to hi. Go gives some number outside this range. The model stops there.
func truncated[T int | int8 | int32 | int64 | uint8 | uint32 | uint64](name string, bits uint64, x, lo, hi float64, convert func() T) {
	if y := math.Trunc(x); !(lo <= y && y < hi) {
		show(name, []uint64{bits})
		return
	}
	show(name, []uint64{bits}, uint64(convert()))
}

func TestNativeTruncation(t *testing.T) {
	numbers := slices.Clone(edges)
	for _, limit := range []float64{0, 1, 1 << 7, 1 << 8, 1 << 31, 1 << 32, 1 << 53, 1 << 63, 1 << 64} {
		for _, x := range []float64{limit, limit - 1, limit + 1, limit - 0.5, limit + 0.5, math.Nextafter(limit, 0), math.Nextafter(limit, math.Inf(1)), limit - 1 - 0x1p-20} {
			numbers = append(numbers, math.Float64bits(x), math.Float64bits(-x))
		}
	}
	r := rand.New(rand.NewPCG(3, 4))
	for i := range 100 {
		numbers = append(numbers, r.Uint64()&(1<<63|1<<52-1)|uint64(1020+i%68)<<52)
	}
	for _, b := range numbers {
		x := math.Float64frombits(b)
		const limit = -math.MinInt
		truncated("ToInt", b, x, -limit, limit, func() int { return ToInt(x) })
		truncated("ToInt8", b, x, -1<<7, 1<<7, func() int8 { return ToInt8(x) })
		truncated("ToInt32", b, x, -1<<31, 1<<31, func() int32 { return ToInt32(x) })
		truncated("ToInt64", b, x, -1<<63, 1<<63, func() int64 { return ToInt64(x) })
		truncated("ToUint8", b, x, 0, 1<<8, func() uint8 { return ToUint8(x) })
		truncated("ToUint32", b, x, 0, 1<<32, func() uint32 { return ToUint32(x) })
		truncated("ToUint64", b, x, 0, 1<<64, func() uint64 { return ToUint64(x) })
		y := float32(x)
		truncated("FromFloat32", uint64(math.Float32bits(y)), float64(y), -1<<63, 1<<63, func() int64 { return FromFloat32(y) })
	}
	for i := 0; i+2 < len(numbers); i += 4 {
		b := numbers[i]
		in, sum := numbers[i:i+3], 0
		inside := !slices.ContainsFunc(in, func(b uint64) bool {
			y := math.Trunc(math.Float64frombits(b))
			return !(math.MinInt <= y && y < -math.MinInt)
		})
		xs := []float64{math.Float64frombits(b), math.Float64frombits(in[1]), math.Float64frombits(in[2])}
		if inside {
			sum = Whole(xs)
			show("Whole", in, uint64(sum))
		} else {
			show("Whole", in)
		}
	}
}
