package core

import "testing"

func TestImportable(t *testing.T) {
	for _, tc := range []struct {
		path, from string
		want       bool
	}{
		{"example.org/pay/lib", "example.org/pay", true},
		{"example.org/pay/internal/x", "example.org/pay", true},
		{"example.org/pay/internal/x", "example.org/pay_test", true},
		{"example.org/pay/internal", "example.org/pay/till", true},
		{"example.org/pay/lib/internal/x", "example.org/pay", false},
		{"example.org/pay/internal/x", "example.org/payroll", false},
		{"example.org/pay/internal/lib/internal/x", "example.org/pay", false},
		{"internal/poll", "example.org/pay", false},
		{"vendor/golang.org/x/net", "example.org/pay", false},
	} {
		if got := importable(tc.path, tc.from); got != tc.want {
			t.Errorf("importable(%q, %q) = %v", tc.path, tc.from, got)
		}
	}
}
