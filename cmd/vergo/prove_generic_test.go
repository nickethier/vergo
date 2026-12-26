package main

import (
	"os"
	"strings"
	"testing"
)

// The benchmark service has rules about generic types. One of them is false.
func TestGenericRules(t *testing.T) {
	source, err := os.ReadFile("../../testdata/rules/shop/access.go")
	if err != nil {
		t.Fatal(err)
	}
	tests, err := os.ReadFile("../../testdata/rules/shop/access_test.go")
	if err != nil {
		t.Fatal(err)
	}
	proveRules(t, string(source), strings.Replace(string(tests), "RuleLimitedAlways", "RuleFalseLimitedAlways", 1), 14)
}
