package core_test

import (
	"path"
	"path/filepath"
	"reflect"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/paths"
)

var pathFunctions = map[string]any{
	"Clean": paths.Clean, "Safe": paths.Safe, "Dir": paths.Dir, "Base": paths.Base, "Ext": paths.Ext, "Join": paths.Join,
	"FileClean": paths.FileClean, "FileDir": paths.FileDir, "FileBase": paths.FileBase, "FileExt": paths.FileExt,
	"FileJoin": paths.FileJoin, "Slashes": paths.Slashes,
}

// shortPaths returns every text of at most n of the bytes that matter to a path.
func shortPaths(n int) []string {
	out := []string{""}
	for from := 0; n > 0; n-- {
		end := len(out)
		for _, s := range out[from:end] {
			out = append(out, s+"/", s+".", s+"a")
		}
		from = end
	}
	return out
}

// Compare compiled Go, the evaluator and both Lean definitions for functions on
// paths. The models have other code than Go for the buffer that Clean writes to.
func TestPaths(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	one, two := map[string]any{}, map[string]any{}
	for name, f := range pathFunctions {
		if reflect.TypeOf(f).NumIn() == 1 {
			one[name] = f
		} else {
			two[name] = f
		}
	}
	compareFunctions(t, "./testdata/paths", one, func(reflect.Type) any {
		return append(shortPaths(2), "a..", "..a", "/..", "a/..", "../a", "é/a", "...")
	})
	compareFunctions(t, "./testdata/paths", two, func(reflect.Type) any {
		return []string{"", "/", ".", "a"}
	})
}

// The evaluator is faster than Lean, so it can try more paths.
func TestShortPaths(t *testing.T) {
	longer := []string{"../../a", "a/../../b", "/../a/./b/", "a//b/../c", "/a/b/../..", "aé/..x/..."}
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	for _, arch := range []string{"386", "amd64"} {
		for name, fn := range pathFunctions {
			t.Run(arch+"/"+name, func(t *testing.T) {
				t.Setenv("GOARCH", arch)
				p := evalLoad(t, "./testdata/paths", ".", name)
				check := func(want string, in ...string) {
					var args []core.Value
					for _, s := range in {
						v, _ := encodeValue(reflect.ValueOf(s))
						args = append(args, v)
					}
					v, _ := encodeValue(reflect.ValueOf(want))
					got, err := core.Execute(p, args)
					if err != nil || got.Status != core.Returned || !sameValues(got.Results, []core.Value{v}) {
						t.Fatalf("%q: got %+v, %v, want %q", in, got, err, want)
					}
				}
				switch f := fn.(type) {
				case func(string) string:
					for _, s := range append(shortPaths(4), longer...) {
						check(f(s), s)
					}
				case func(string, string) string:
					for _, a := range shortPaths(2) {
						for _, b := range shortPaths(2) {
							check(f(a, b), a, b)
						}
					}
				}
			})
		}
	}
}

// buffer is the lazybuf of package path as the models have it.
type buffer struct {
	s   string
	buf []byte
	w   int
}

func (b *buffer) index(i int) byte { return b.buf[i] }
func (b *buffer) append(c byte)    { _ = b.s[b.w]; b.buf = append(b.buf[:b.w], c); b.w++ }
func (b *buffer) string() string   { return string(b.buf[:b.w]) }

// original is the lazybuf of package path in Go.
type original struct {
	s   string
	buf []byte
	w   int
}

func (b *original) index(i int) byte {
	if b.buf != nil {
		return b.buf[i]
	}
	return b.s[i]
}

func (b *original) append(c byte) {
	if b.buf == nil {
		if b.w < len(b.s) && b.s[b.w] == c {
			b.w++
			return
		}
		b.buf = make([]byte, len(b.s))
		copy(b.buf, b.s[:b.w])
	}
	b.buf[b.w] = c
	b.w++
}

func (b *original) string() string {
	if b.buf == nil {
		return b.s[:b.w]
	}
	return string(b.buf[:b.w])
}

// Both buffers return and panic alike after any few appends and steps back.
func TestPathBufferMethods(t *testing.T) {
	const steps = "ab-"
	for _, s := range []string{"", "a", "ab", "ba", "aab", "abab"} {
		for n := 0; n <= 7; n++ {
			for code := range power(len(steps), n) {
				model, real := &buffer{s: s}, &original{s: s}
				for range n {
					step := steps[code%len(steps)]
					code /= len(steps)
					if step == '-' {
						if real.w == 0 {
							break
						}
						real.w--
						model.w--
						if real.index(real.w) != model.index(model.w) {
							t.Fatalf("%q: index", s)
						}
						continue
					}
					_, wantPanic := native(func() uint64 { real.append(step); return 0 })
					_, panics := native(func() uint64 { model.append(step); return 0 })
					if panics != wantPanic {
						t.Fatalf("%q: append panics: %v, want %v", s, panics, wantPanic)
					}
					if panics {
						break
					}
					if real.string() != model.string() {
						t.Fatalf("%q: got %q, want %q", s, model.string(), real.string())
					}
				}
			}
		}
	}
}

func power(x, n int) int {
	out := 1
	for range n {
		out *= x
	}
	return out
}

// Vergo knows only the types of the standard library, and only while their source
// is the one that it expects.
func TestPathBufferBoundary(t *testing.T) {
	t.Setenv("GOOS", "linux")
	t.Setenv("GOARCH", "amd64")
	t.Setenv("GOWORK", "off")
	const fixture = "../../testdata/conformance/m108_path"
	for name, want := range map[string]string{
		"Copied": "use of an element after its slice was replaced",
		"Here":   "path/filepath.Abs",
		"Links":  "path/filepath.EvalSymlinks",
	} {
		if _, err := core.Load(fixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	// Windows has other separators.
	t.Setenv("GOOS", "windows")
	if _, err := core.Load(fixture, ".", "FileClean"); err == nil {
		t.Error("accepted filepath.Clean on Windows")
	}
	if path.Clean("a/..") != filepath.Clean("a/..") {
		t.Error("the packages differ")
	}
}
