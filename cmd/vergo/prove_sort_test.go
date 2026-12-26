package main

import (
	"os"
	"strings"
	"testing"
)

func TestSortingRules(t *testing.T) {
	source, err := os.ReadFile("../../testdata/rules/shop/rankings.go")
	if err != nil {
		t.Fatal(err)
	}
	tests, err := os.ReadFile("../../testdata/rules/shop/rankings_test.go")
	if err != nil {
		t.Fatal(err)
	}
	proveRules(t, string(source), strings.Replace(string(tests), "func RuleBestReviewsTies", "func RuleFalseBestReviewsTies", 1), 15)
}
