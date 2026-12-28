package main

import "testing"

const productSource = `package pay

import (
	"errors"
	"math/bits"
)

var errTooLarge = errors.New("too large")

// Area divides again to see whether the product was too large.
func Area(w, h uint64) (uint64, error) {
	a := w * h
	if h != 0 && a/h != w {
		return 0, errTooLarge
	}
	return a, nil
}

func Capped(price, count uint32) uint32 {
	if price == 0 || count == 0 {
		return 0
	}
	total := price * count
	if total/price != count {
		return 1<<32 - 1
	}
	return total
}

func Total(price, count uint64) uint64 {
	high, low := bits.Mul64(price, count)
	if high != 0 {
		return 1<<64 - 1
	}
	return low
}

func Rows(height, count int) (int, bool) {
	if height < 0 || count <= 0 {
		return 0, false
	}
	all := height * count
	return all, all/count == height
}
`

const productTests = `package pay

import "math/bits"

func RuleArea(w, h uint64) bool {
	high, low := bits.Mul64(w, h)
	a, err := Area(w, h)
	if err != nil {
		return high != 0 && a == 0
	}
	return high == 0 && a == low
}

func RuleCappedNotLess(price, count uint32) bool { return count == 0 || Capped(price, count) >= price }
func RuleCapped(price, count uint32) bool {
	return uint64(Capped(price, count)) == min(uint64(price)*uint64(count), 1<<32-1)
}
func RuleTotal(price, count uint64) bool { return price == 0 || Total(price, count) >= count }
func RuleRows(height, count int) bool    { all, ok := Rows(height, count); return !ok || all >= height }

func RuleFalseTotal(price, count uint64) bool { return price == 0 || Total(price, count) > count }
func RuleFalseRows(height, count int) bool    { all, ok := Rows(height, count); return !ok || all > height }
func RuleFalseCapped(price, count uint32) bool { return Capped(price, count) == price*count }
`

func TestProductRules(t *testing.T) {
	proveRules(t, productSource, productTests, 8)
}
