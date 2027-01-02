package clonedfields

import "testing"

// Keep native witnesses even for cases that the compiler refuses.
func TestIdentity(t *testing.T) {
	for _, test := range []struct {
		name      string
		got, want int
	}{
		{"copy", Copied(10), 1},
		{"shared", Shared(10), 0},
		{"shared after", CopyAfter(10), 0},
		{"field", CaptureField(10), 1},
		{"old", CaptureOld(10), -1},
		{"clone", CaptureClone(10), 11},
		{"replace", ReplaceDuringRange(10), -1},
		{"restore", Restore(10, true), 11},
		{"independent", Restore(10, false), 10},
		{"nested", Shallow(10), 1},
		{"slice", SharedSlice(10), 1},
		{"cross-key", CrossRead(10), 23},
	} {
		if test.got != test.want {
			t.Errorf("%s: got %d, want %d", test.name, test.got, test.want)
		}
	}
}

func TestNil(t *testing.T) {
	if !StillNil(stock{}) || StillNil(stock{M: map[string]int{}}) {
		t.Fatal("clone changed nilness")
	}
	defer func() {
		if recover() == nil {
			t.Error("write after nil range should panic")
		}
	}()
	WriteAfter(stock{})
}
