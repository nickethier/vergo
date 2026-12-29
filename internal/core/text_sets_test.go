package core

import (
	"fmt"
	"go/types"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"golang.org/x/tools/go/packages"
)

// Compare the loops that stand for strings.IndexAny and the functions like it with
// Go, for all short texts of some pieces, also after a prefix that makes Go use
// its table of bits. The pieces have characters of every length and bytes that are
// not UTF-8.
func TestSetSearches(t *testing.T) {
	t.Setenv("GOWORK", "off")
	pkgs, err := packages.Load(&packages.Config{Mode: packages.NeedName | packages.NeedTypes | packages.NeedImports | packages.NeedDeps}, "strings", "bytes")
	if err != nil {
		t.Fatal(err)
	}
	dir := t.TempDir()
	write := func(name, text string) {
		path := filepath.Join(dir, name)
		if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(path, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	sets := []string{"", "a", "ab", "/.", "b0123456789", "é", "é€", "a😀", "\xff", "\xa9b", "\xc3", "\ufffd", "\ufffda", "😀\xffé/"}
	var calls strings.Builder
	files := 0
	for _, p := range pkgs {
		for _, name := range []string{"IndexAny", "LastIndexAny", "ContainsAny"} {
			f := p.Types.Scope().Lookup(name).(*types.Func)
			if setSearches[f.FullName()] == nil {
				t.Fatalf("%s is missing", f.FullName())
			}
			for i := range len(sets) + 1 {
				var set *string
				at, arg := "x", ", x"
				if i < len(sets) {
					set, arg = &sets[i], ""
					at = fmt.Sprintf("%q", *set)
				}
				local := fmt.Sprintf("Set%d", files)
				source := setSource(f, set, local)
				_, rest, _ := strings.Cut(source, "\n")
				write(fmt.Sprintf("set%d.go", files), "package main\n"+rest)
				files++
				text := "s"
				if p.Name == "bytes" {
					text = "[]byte(s)"
				}
				fmt.Fprintf(&calls, "\tcheck(%q, func(s, x string) (any, any) { return %s.%s(%s, %s), %s(%s%s) }, %v)\n", f.FullName()+" "+at, p.Name, name, text, at, local, text, arg, i == len(sets))
			}
		}
	}
	write("go.mod", "module example.org/sets\n\ngo 1.26\n")
	write("main.go", `package main

import (
	"bytes"
	"fmt"
	"os"
	"strings"
)

var pieces = []string{"a", "b", "/", "7", "é", "€", "😀", "\xff", "\xc3", "\xa9", "\xe2\x82", "\ufffd"}

func check(name string, both func(s, x string) (any, any), variable bool) {
	texts := []string{""}
	for range 3 {
		for _, s := range texts[:len(texts):len(texts)] {
			for _, p := range pieces {
				texts = append(texts, s+p)
			}
		}
	}
	sets := []string{""}
	if variable {
		texts, sets = texts[:len(pieces)*20], `+fmt.Sprintf("%#v", sets)+`
	}
	for _, s := range texts {
		for _, x := range sets {
			for _, s := range []string{s, "zzzzzzzzzzzz" + s, s + "zzzzzzzzzzzz"} {
				if want, got := both(s, x); got != want {
					fmt.Printf("%s: %q %q: got %v, want %v\n", name, s, x, got, want)
					os.Exit(1)
				}
			}
		}
	}
}

func main() {
`+calls.String()+"\tfmt.Println(\"ok\")\n}\n\nvar _, _ = strings.Index, bytes.Index\n")
	cmd := exec.Command("go", "run", ".")
	cmd.Dir = dir
	out, err := cmd.CombinedOutput()
	if err != nil || !strings.HasSuffix(string(out), "ok\n") {
		t.Fatalf("%v\n%s", err, out[:min(len(out), 3000)])
	}
}

// A constant set becomes a condition, and a large one stays a loop.
func TestSetConditions(t *testing.T) {
	odd := func(n int) string {
		var out []rune
		for i := range n {
			out = append(out, rune(2*i+1))
		}
		return string(out)
	}
	for set, want := range map[string]string{
		"": "false", "a": "c == 97", "ba": "c == 97 || c == 98", "0123456789": "48 <= c && c <= 57",
		"\xff\xc3": "c == 65533", "aaZ": "c == 90 || c == 97", odd(maxSet + 1): "",
	} {
		if got := setCondition(set); got != want {
			t.Errorf("%q: got %s", set, got)
		}
	}
	if got := setCondition(odd(maxSet)); len(strings.Split(got, " || ")) != maxSet {
		t.Error(got)
	}
}
