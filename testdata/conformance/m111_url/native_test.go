package addresses

import "testing"

// TestNames pins what Go does with addresses whose model leaves an answer open.
func TestNames(t *testing.T) {
	for raw, want := range map[string]string{
		"http://[::1]:80/": "[::1]:80", "http://[fe80::1%25en0]": "[fe80::1%en0]", "http://[1.2.3.4]": "", "http://[::ffff:1.2.3.4]": "[::ffff:1.2.3.4]",
		"http://a:1:2": "", "db://a:1:2": "a:1:2",
	} {
		if got := Host(raw); got != want {
			t.Errorf("Host(%q) = %q, want %q", raw, got, want)
		}
	}
	// The setting is read again for every call.
	t.Setenv("GODEBUG", "urlstrictcolons=0")
	if got := Host("http://a:1:2"); got != "a:1:2" {
		t.Errorf("with the old rule for colons: %q", got)
	}
}
