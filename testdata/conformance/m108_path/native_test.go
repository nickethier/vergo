package paths

import "testing"

// TestPaths shows with compiled Go what the contracts and the rejected functions
// are about.
func TestPaths(t *testing.T) {
	for in, want := range map[string]string{
		"": "/", "a": "/a", "../a": "/a", "a//b/./c": "/a/b/c", "a/../../b": "/b", "/..": "/", "a..b/...": "/a..b/...",
	} {
		if got := Safe(in); got != want {
			t.Errorf("Safe(%q) = %q", in, got)
		}
		if got := SafeFile(in); got != want {
			t.Errorf("SafeFile(%q) = %q", in, got)
		}
	}
	for in, want := range map[string]string{"../../etc/passwd": "/srv/etc/passwd", "": "/srv", "..": "/srv"} {
		if got := Upload(in); got != want {
			t.Errorf("Upload(%q) = %q", in, got)
		}
	}
	// path.Join alone does not keep the path below the directory.
	if got := Join("/srv", "../etc"); got != "/etc" {
		t.Errorf("Join leads to %q", got)
	}
	// A copy of the buffer keeps no memory of its own while the text is the same.
	if Copied("/a") != 1 {
		t.Error("Copied")
	}
}
