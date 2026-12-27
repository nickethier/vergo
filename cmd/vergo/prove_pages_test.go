package main

import (
	"os"
	"strings"
	"testing"
)

// The limit in the code is a quotient, and only that shows that the product of
// the page and its size cannot wrap around.
func TestPageRules(t *testing.T) {
	read := func(name string) string {
		data, err := os.ReadFile("../../testdata/rules/shop/" + name)
		if err != nil {
			t.Fatal(err)
		}
		return strings.Replace(string(data), "package shop", "package pay", 1)
	}
	tests := strings.Replace(read("pages_test.go"), "RulePreview", "RuleFalsePreview", 1)
	proveRules(t, read("pages.go"), tests, 3)
}
