package core

import (
	"fmt"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"
)

// The functions in base64Encodings and Go's encodings return the same text for
// every block of up to three bytes. Both take the bytes in blocks of three, so
// longer texts need only a sample.
func TestBase64Stand(t *testing.T) {
	var table strings.Builder
	files := map[string]string{"go.mod": "module text\n\ngo 1.26\n"}
	for _, name := range slices.Sorted(maps.Keys(base64Encodings)) {
		source := strings.Replace(base64Encodings[name], "package text", "package main", 1)
		files[name+".go"] = strings.Replace(source, "func base64Text", "func text"+name, 1)
		fmt.Fprintf(&table, "\t{%q, base64.%s.EncodeToString, text%s},\n", name, name, name)
	}
	files["main.go"] = `package main

import (
	"encoding/base64"
	"fmt"
	"math/rand/v2"
	"os"
)

var encodings = []struct {
	name string
	want func([]byte) string
	got  func(string) string
}{
` + table.String() + `}

func check(src []byte) {
	for _, e := range encodings {
		if got, want := e.got(string(src)), e.want(src); got != want {
			fmt.Printf("%s of %v is %q, want %q\n", e.name, src, got, want)
			os.Exit(1)
		}
	}
}

func main() {
	check(nil)
	for a := range 1 << 8 {
		check([]byte{byte(a)})
	}
	for a := range 1 << 16 {
		check([]byte{byte(a >> 8), byte(a)})
	}
	for a := range 1 << 24 {
		check([]byte{byte(a >> 16), byte(a >> 8), byte(a)})
	}
	r := rand.New(rand.NewPCG(1, 1))
	for i := range 100000 {
		src := make([]byte, i%100)
		for j := range src {
			src[j] = byte(r.Uint32())
		}
		check(src)
	}
}
`
	dir := t.TempDir()
	for name, text := range files {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	run := exec.Command("go", "run", ".")
	run.Dir = dir
	run.Env = append(os.Environ(), "GOWORK=off", "GOFLAGS=")
	if out, err := run.CombinedOutput(); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}

func TestBase64Uses(t *testing.T) {
	for name, tc := range map[string]struct{ code, want string }{
		"known":  {`func F(b []byte) string { return base64.URLEncoding.EncodeToString(b) }`, ""},
		"local":  {`func F(b [4]byte) string { return base64.RawStdEncoding.EncodeToString(b[:]) }`, ""},
		"own":    {`var own = base64.NewEncoding(alphabet); func F(b []byte) string { return own.EncodeToString(b) }`, "package variable own"},
		"param":  {`func F(e *base64.Encoding, b []byte) string { return e.EncodeToString(b) }`, "store to read-only slice"},
		"strict": {`func F(b []byte) string { return base64.StdEncoding.Strict().EncodeToString(b) }`, "package variable StdEncoding"},
		// G can run before F.
		"other":   {`func F(b []byte) string { return base64.URLEncoding.EncodeToString(b) }; func G() { base64.URLEncoding = base64.StdEncoding }`, "package variable URLEncoding"},
		"content": {`func F(b []byte) string { return base64.URLEncoding.EncodeToString(b) }; func G() { *base64.URLEncoding = *base64.StdEncoding }`, "package variable URLEncoding"},
		"pointer": {`func F(b []byte) string { return base64.URLEncoding.EncodeToString(b) }; func G(e *base64.Encoding) { *e = *base64.StdEncoding }`, "package variable URLEncoding"},
		"address": {`func F(b []byte) string { return base64.URLEncoding.EncodeToString(b) }; func G() **base64.Encoding { return &base64.URLEncoding }`, "package variable URLEncoding"},
	} {
		t.Run(name, func(t *testing.T) {
			dir := t.TempDir()
			source := "package text\n\nimport \"encoding/base64\"\n\nconst alphabet = \"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789-_\"\n\n" + tc.code + "\n"
			for name, text := range map[string]string{"go.mod": "module text\n\ngo 1.26\n", "text.go": source} {
				if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			p, err := Load(dir, ".", "F")
			if (err == nil) != (tc.want == "") || err != nil && !strings.Contains(err.Error(), tc.want) {
				t.Fatalf("want %q, got %v", tc.want, err)
			}
			if err == nil && !strings.Contains(fmt.Sprint(ModelAssumptions([]*Program{p})), "encoding/base64.") {
				t.Fatal("no assumption names the encoding")
			}
		})
	}
}
