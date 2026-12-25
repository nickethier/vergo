package main

import "testing"

// Rules about shifts and masks. Each false rule is a true one with the code or
// the bound changed.
const bitsSource = `package pay

import "errors"

func Unzig(n uint64) int64 { return int64(n>>1) ^ -int64(n&1) }
func Zig(n int64) uint64   { return uint64(n<<1) ^ uint64(n>>63) }

// ZigLogical shifts in zeros in place of the sign.
func ZigLogical(n int64) uint64 { return uint64(n<<1) ^ uint64(n)>>63 }

type Perm uint32

func (p Perm) With(q Perm) Perm    { return p | q }
func (p Perm) Without(q Perm) Perm { return p &^ q }
func (p Perm) Toggle(q Perm) Perm  { return p ^ q }
func (p Perm) Can(q Perm) bool     { return p&q == q }

func Put(x uint32) [4]byte { return [4]byte{byte(x >> 24), byte(x >> 16), byte(x >> 8), byte(x)} }
func Get(b [4]byte) uint32 {
	return uint32(b[0])<<24 | uint32(b[1])<<16 | uint32(b[2])<<8 | uint32(b[3])
}
func GetLittle(b [4]byte) uint32 {
	return uint32(b[3])<<24 | uint32(b[2])<<16 | uint32(b[1])<<8 | uint32(b[0])
}

type Header struct {
	Version, Kind uint8
	Length        uint16
}

func (h Header) Encode() uint32 {
	return uint32(h.Version&15)<<28 | uint32(h.Kind&15)<<24 | uint32(h.Length)
}
func Decode(w uint32) (Header, error) {
	h := Header{uint8(w >> 28), uint8(w >> 24 & 15), uint16(w)}
	if h.Version == 0 {
		return Header{}, errors.New("bad version")
	}
	return h, nil
}

func Average(a, b uint32) uint32 { return a&b + (a^b)>>1 }

func PowerOfTwo(x uint32) bool { return x != 0 && x&(x-1) == 0 }

func Abs(x int32) int32 {
	m := x >> 31
	return (x ^ m) - m
}

func Ones(x uint8) uint8 {
	x -= x >> 1 & 0x55
	x = x&0x33 + x>>2&0x33
	return (x + x>>4) & 0x0f
}

func SetBit(x uint64, i uint) uint64 { return x | 1<<(i&63) }
func HasBit(x uint64, i uint) bool   { return x>>(i&63)&1 == 1 }
`

const bitsTests = `package pay

func RuleZig(n uint64) bool { return Zig(Unzig(n)) == n }
func RuleZag(n int64) bool  { return Unzig(Zig(n)) == n }
func RuleWith(p, q, r Perm) bool {
	return p.With(q).Can(q) && (!p.Can(r) || p.With(q).Can(r))
}
func RuleWithout(p, q Perm) bool { return p.With(q).Without(q) == p.Without(q) }
func RuleToggle(p, q Perm) bool  { return p.Toggle(q).Toggle(q) == p }
func RulePut(x uint32) bool      { return Get(Put(x)) == x }
func RuleHeader(h Header) bool {
	if h.Version == 0 || h.Version > 15 || h.Kind > 15 {
		return true
	}
	d, err := Decode(h.Encode())
	return err == nil && d == h
}
func RuleAverage(a, b uint32) bool { return uint64(Average(a, b)) == (uint64(a)+uint64(b))/2 }
func RulePowerOfTwo(x uint32) bool {
	return !PowerOfTwo(x) || x > 7 || x == 1 || x == 2 || x == 4
}
func RuleAbs(x int32) bool     { return x == -1<<31 || Abs(x) >= 0 && (Abs(x) == x || Abs(x) == -x) }
func RuleOnes(x uint8) bool    { return Ones(x) <= 8 && (Ones(x) == 0) == (x == 0) }
func RuleSetBit(x uint64, i uint) bool { return HasBit(SetBit(x, i), i) }
func RuleSetOther(x uint64, i, j uint) bool {
	return i&63 == j&63 || HasBit(SetBit(x, i), j) == HasBit(x, j)
}

func RuleFalseZag(n int64) bool        { return Unzig(ZigLogical(n)) == n }
func RuleFalseWithout(p, q Perm) bool  { return !p.Without(q).Can(q) }
func RuleFalsePut(x uint32) bool       { return GetLittle(Put(x)) == x }
func RuleFalseHeader(h Header) bool    { d, err := Decode(h.Encode()); return err != nil || d == h }
func RuleFalseAverage(a, b uint32) bool { return Average(a, b) == (a+b)/2 }
func RuleFalsePowerOfTwo(x uint32) bool { return !PowerOfTwo(x) || x != 1<<31 }
func RuleFalseAbs(x int32) bool        { return Abs(x) >= 0 }
func RuleFalseSetOther(x uint64, i, j uint) bool {
	return i == j || HasBit(SetBit(x, i), j) == HasBit(x, j)
}
`

func TestBitRules(t *testing.T) {
	proveRules(t, bitsSource, bitsTests, 21)
}
