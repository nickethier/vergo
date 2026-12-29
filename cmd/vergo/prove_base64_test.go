package main

import (
	"strings"
	"testing"
)

const base64Rules = `package pay

func RuleBytes(x int) bool                   { return Std([]byte("hi")) == "aGk=" && Raw([]byte{251, 255}) == "-_8" }
func RuleOneByte(x byte) bool                { return len(Raw([]byte{x})) == 2 && len(Std([]byte{x})) == 4 }
func RuleKeepsState(s string, n, m int) bool { return Token(s, n) == Token(s, m) }

func RuleFalseAlphabet(x byte) bool          { return Raw([]byte{x, x, x}) == Std([]byte{x, x, x}) }
func RuleFalsePadding(x byte) bool           { return len(Raw([]byte{x, x})) == len(Std([]byte{x, x})) }
func RuleFalseBytes(x int) bool              { return Std([]byte{251, 255}) == "-_8=" }
func RuleFalseChar(x byte) bool              { return Raw([]byte{x})[0] != '_' }
`

func TestBase64Rules(t *testing.T) {
	proveRules(t, `package pay

import (
	"crypto/sha256"
	"encoding/base64"
)

func Std(b []byte) string { return base64.StdEncoding.EncodeToString(b) }
func Raw(b []byte) string { return base64.RawURLEncoding.EncodeToString(b) }

// Token does not use attempts.
func Token(s string, attempts int) string {
	h := sha256.Sum256([]byte(s))
	return base64.RawURLEncoding.EncodeToString(h[:])
}
`, base64Rules, strings.Count(base64Rules, "\nfunc Rule"))
}
