package main

import "testing"

const shortenSource = `package pay

import "strings"

func Unit(size string) string   { return strings.TrimLeft(size, "0123456789") }
func Folder(path string) string { return strings.TrimRight(path, "/") }
func Slug(s string) string      { return strings.TrimRight(s, "-_.") }
func Bare(s string) string      { return strings.Trim(s, "\"'") }
func Version(tag string) string { return strings.TrimLeft(tag, "vV") }

func Zeros(s string) string {
	for len(s) > 1 && s[0] == '0' {
		s = s[1:]
	}
	return s
}

func Drain(xs []int) int {
	n := 0
	for len(xs) > 0 {
		if xs[0] > 0 {
			n++
		}
		xs = xs[1:]
	}
	return n
}
`

const shortenTests = `package pay

func RuleUnit(s string) bool { u := Unit(s); return u == "" || u[0] < '0' || u[0] > '9' }
func RuleUnitShorter(s string) bool { return len(Unit(s)) <= len(s) }
func RuleUnitKeeps(s string) bool { return s == "" || s[0] <= '9' && s[0] >= '0' || Unit(s) == s }
func RuleFolder(s string) bool { f := Folder(s); return f == "" || f[len(f)-1] != '/' }
func RuleSlug(s string) bool { f := Slug(s); return f == "" || f[len(f)-1] != '-' && f[len(f)-1] != '.' }
func RuleSlugShorter(s string) bool { return len(Slug(s)) <= len(s) }
func RuleBareStart(s string) bool { f := Bare(s); return f == "" || f[0] != '"' }
func RuleVersion(s string) bool { v := Version(s); return v == "" || v[0] != 'v' }
func RuleZeros(s string) bool { z := Zeros(s); return len(z) <= 1 || z[0] != '0' }
func RuleZerosEmpty(s string) bool { return s == "" || Zeros(s) != "" }
func RuleDrain(xs []int) bool { return Drain(xs) <= len(xs) }
func RuleDrainPositive(xs []int) bool { return Drain(xs) >= 0 }

func RuleFalseUnit(s string) bool { u := Unit(s); return u == "" || u[0] < '1' || u[0] > ':' }
func RuleFalseKeeps(s string) bool { return s == "" || s[0] == '0' || Unit(s) == s }
func RuleFalseSlug(s string) bool { f := Slug(s); return f == "" || f[len(f)-1] != ',' }
func RuleFalseDrain(xs []int) bool { return Drain(xs) < 3 }
`

// These loops take elements off a list until something stops them.
func TestShorteningRules(t *testing.T) {
	proveRules(t, shortenSource, shortenTests, 16)
}
