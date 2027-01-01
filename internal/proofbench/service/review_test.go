package service

import (
	"bytes"
	"errors"
	"os"
	"testing"
)

func TestReview(t *testing.T) {
	read := func(name string) []byte {
		t.Helper()
		b, err := os.ReadFile("../../../testdata/rules/shop/" + name)
		if err != nil {
			t.Fatal(err)
		}
		return b
	}
	impl, rules := read("shop.go"), read("shop_test.go")
	if err := review(impl, rules); err != nil {
		t.Fatal(err)
	}

	for _, tc := range []struct {
		name, before, after string
		inRules             bool
	}{
		{"enum", "Open State = iota", "Open State = iota + 1", false},
		{"withdraw guard", "if n > a.Balance {", "if n >= a.Balance {", false},
		{"alias write", "a.Balance -= n", "p := &a.Balance; *p += n", false},
		{"nil receiver", "a := Account{bal}", "var a *Account", true},
		{"slice mutation", "t += x", "t += x; xs[0] = x", false},
		{"range exit", "t += x", "t += x; break", false},
		{"byte equality", "if x == s {", "if strings.EqualFold(x, s) {", false},
		{"nil distinction", "len(xs) != 0 || Sum(xs) == 0", "xs != nil || Sum(xs) == 0", true},
		{"bounds", "Contains(xs, xs[0])", "Contains(xs, xs[1])", true},
		{"short circuit", "len(xs) == 0 || Contains", "len(xs) == 0 && Contains", true},
		{"initialization", "type State int", "func init() { ErrInsufficient = nil }\ntype State int", false},
	} {
		t.Run(tc.name, func(t *testing.T) {
			edit := func(src []byte) []byte {
				t.Helper()
				edited := bytes.Replace(src, []byte(tc.before), []byte(tc.after), 1)
				if bytes.Equal(edited, src) {
					t.Fatalf("missing edit target %q", tc.before)
				}
				return edited
			}
			i, r := impl, rules
			if tc.inRules {
				r = edit(rules)
			} else {
				i = edit(impl)
			}
			if err := review(i, r); !errors.Is(err, ErrUnsupported) {
				t.Fatalf("review returned %v, want unsupported", err)
			}
		})
	}
}
