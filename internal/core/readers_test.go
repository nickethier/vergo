package core_test

import (
	"maps"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const readerFixture = "../../testdata/conformance/m119_readers"

// Reports name the two assumptions about code that Vergo does not translate, and
// only where a function needs them.
func TestReaderAssumptions(t *testing.T) {
	for name, want := range map[string]string{
		"Check":  ".printing",
		"Encode": "",
		"Pair":   "",
		"Show":   ".printing",
		"Split":  ".io.ReadAll",
	} {
		p := evalLoad(t, readerFixture, ".", name)
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			var found []string
			for _, key := range slices.Sorted(maps.Keys(core.ModelAssumptions([]*core.Program{p}))) {
				for _, suffix := range []string{".printing", ".io.ReadAll"} {
					if strings.HasPrefix(key, "erased.") && strings.HasSuffix(key, suffix) {
						found = append(found, suffix)
					}
				}
			}
			if got := strings.Join(found, " "); got != want {
				t.Errorf("%s: got assumptions %q, want %q", name, got, want)
			}
		}
	}
}

// A decoder that one pass of a loop makes and an inner loop changes starts from
// its new value, not from the one of the first pass.
func TestReaderRestart(t *testing.T) {
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		p := evalLoad(t, readerFixture, ".", "Restart")
		q, _ := replayModel(t, p)
		for _, p := range []*core.Program{p, q} {
			got, err := core.ExecuteFuel(p, []core.Value{{Slice: []uint64{1, 20, 100}}}, 9)
			if err != nil || got.Status != core.Returned || got.Results[0].Word != 121 {
				t.Errorf("%s: got %+v and error %v, want 121", arch, got, err)
			}
		}
	}
}

func TestReaderUses(t *testing.T) {
	for name, want := range map[string]string{
		"Copied":   "method call on an interface that can hold values of unknown types",
		"Exactly":  "io.ReadFull",
		"File":     "io.ReadAll",
		"Kept":     "unsupported local storage or address use",
		"Shared":   "method call on an interface that can hold values of unknown types",
		"TypeName": "fmt.Sprintf with a verb other than %s, %d and %v",
		"Wrapped":  "a format that Vergo cannot read",
	} {
		if _, err := core.Load(readerFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: got error %v, want %q", name, err, want)
		}
	}
}

// A bound that does not fit an int must not wrap back into range.
func TestWideBounds(t *testing.T) {
	dir := t.TempDir()
	for name, text := range map[string]string{
		"go.mod": "module example.org/p\n\ngo 1.26\n",
		"p.go":   "package p\n\nfunc Cut(s string, a, b int64) string { return s[a:b] }\n",
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		p := evalLoad(t, dir, ".", "Cut")
		q, _ := replayModel(t, p)
		for _, c := range []struct {
			a, b int64
			want string
		}{
			{0, 3, "abc"}, {1, 2, "b"}, {3, 3, ""}, {2, 1, "panic"}, {-1, 2, "panic"}, {0, 4, "panic"},
			{0, 1<<32 + 1, "panic"}, {1 << 32, 1<<32 + 1, "panic"}, {-1 << 32, 3, "panic"}, {0, 1 << 31, "panic"}, {0, 1<<31 - 1, "panic"},
		} {
			for _, p := range []*core.Program{p, q} {
				got, err := core.Execute(p, []core.Value{{Slice: []uint64{'a', 'b', 'c'}}, {Word: uint64(c.a)}, {Word: uint64(c.b)}})
				if err != nil {
					t.Fatal(err)
				}
				text := "panic"
				if got.Status == core.Returned {
					text = ""
					for _, c := range got.Results[0].Slice {
						text += string(rune(c))
					}
				}
				if text != c.want {
					t.Errorf("%s: Cut(%d, %d) is %q, want %q", arch, c.a, c.b, text, c.want)
				}
			}
		}
	}
}
