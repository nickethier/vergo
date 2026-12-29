package core_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const lentTablesModule = `-- go.mod --
module example.com/lent

go 1.26
-- ends/ends.go --
package ends

%s

type Range struct{ From, To []byte }

func End(all bool) []byte {
	if all {
		return none
	}
	return nil
}

func All() Range { return Range{To: none} }
-- a.go --
package lent

import "example.com/lent/ends"

%s

func Text(all bool) string { return string(ends.End(all)) }
`

// A function can return the slice of a package variable if no code writes it.
func TestLentTables(t *testing.T) {
	const none = "var none = []byte{0}\n"
	for name, c := range map[string]struct{ ends, user, want string }{
		"Plain":         {none, "", ""},
		"Read":          {none + "func first() byte { return All().To[0] }", "func size() int { return len(ends.End(true)) }", ""},
		"OwnMemory":     {none + "func fill(b []byte) []byte { c := make([]byte, 3); c[0] = b[0]; return append(c, b...) }", "", ""},
		"Written":       {none + "func set() { End(true)[0] = 1 }", "", "set can change it"},
		"Field":         {none + "func set(r *Range) { r.To[0] = 1 }", "", "set can change it"},
		"OtherField":    {none + "func set(r *Range) { r.From[0] = 1 }", "", ""},
		"FieldAddress":  {none + "func set(r *Range) { p := &r.To; keep(p) }\nfunc keep(p *[]byte) { (*p)[0] = 1 }", "", "keep can change it"},
		"Converted":     {none + "type other struct{ From, To []byte }\nfunc set(r Range) { other(r).To[0] = 1 }", "", "set can change it"},
		"Argument":      {none + "func set(b []byte) { b[0] = 1 }\nfunc run() { set(All().To) }", "", "set can change it"},
		"NoArgument":    {none + "func set(b []byte) { b[0] = 1 }\nfunc run() { set(make([]byte, 1)) }", "", ""},
		"Closure":       {none + "func run() { b := End(true); func() { b[0] = 1 }() }", "", "run can change it"},
		"Dynamic":       {none + "func run(f func([]byte)) { f(none) }", "", "run can change it"},
		"Method":        {none + "func (r Range) set() { r.To[0] = 1 }", "", "the method set can change it"},
		"Interface":     {none + "func run() any { return none }", "", "run can change it"},
		"InList":        {none + "func run() { xs := [][]byte{none}; xs[0][0] = 1 }", "", "run can change it"},
		"InMap":         {none + "func run(m map[int][]byte) { m[1] = none; m[2][0] = 1 }", "", "run can change it"},
		"Channel":       {none + "func run(c chan []byte) { c <- none; (<-c)[0] = 1 }", "", "run can change it"},
		"Append":        {none + "func run() []byte { return append(none[:0], 1) }", "", "run can change it"},
		"Copy":          {none + "func run() { copy(End(true), \"a\") }", "", "run can change it"},
		"Array":         {none + "func run() { (*[1]byte)(none)[0] = 1 }", "", "run can change it"},
		"Element":       {none + "func run() *byte { return &End(true)[0] }", "", "run can change it"},
		"Generic":       {none + "func set[T any](xs []T) { clear(xs) }\nfunc run() { set(none) }", "", "set can change it"},
		"GenericWhole":  {none + "func set[S ~[]byte](xs S) { xs[0] = 1 }\nfunc run() { set(none) }", "", "set can change it"},
		"GenericOther":  {none + "func each[A, B any](xs []A, f func(A) B) (out []B) { for _, x := range xs { out = append(out, f(x)) }; return out }\nfunc run() []int { return each([]string{\"a\"}, func(s string) int { return len(s) }) }\nvar kept = [][]byte{none}", "", ""},
		"GenericList":   {none + "func each[A any](xs []A, f func(A)) { for _, x := range xs { f(x) } }\nfunc run() { each([][]byte{none}, func(b []byte) { b[0] = 1 }) }", "", "each can change it"},
		"LibraryResult": {"import (\"crypto/sha256\"; \"encoding/hex\"; \"strconv\")\n" + none + "func run(s string) (string, []byte) { h := sha256.New(); b, _ := hex.DecodeString(s); b[0] = 1; return hex.EncodeToString(h.Sum(nil)), strconv.AppendInt(nil, 1, 10) }", "", ""},
		"LibraryGets":   {"import \"strconv\"\n" + none + "func run() []byte { return strconv.AppendInt(none[:0], 1, 10) }", "", "run can change it"},
		"LibraryCalls":  {"import \"sync\"\n" + none + "func run() { b := sync.OnceValue(func() []byte { return none })(); b[0] = 1 }", "", "run can change it"},
		"Literal":       {none + "var run = func() { End(true)[0] = 1 }", "", "a function literal can change it"},
		"OtherCalls":    {none, "func set() { ends.End(true)[0] = 1 }", "package example.com/lent can change it"},
		"OtherField2":   {none, "func set() { r := ends.All(); r.To[0] = 1 }", "package example.com/lent can change it"},
		"OtherCopies":   {none, "func set() { copy(ends.All().To, \"a\") }", "package example.com/lent can change it"},
		"OtherReads":    {none, "func get() (byte, []byte) { r := ends.All(); r.To = nil; return ends.End(true)[0], append([]byte{1}, r.To...) }", ""},
	} {
		t.Run(name, func(t *testing.T) {
			t.Setenv("GOWORK", "off")
			dir := t.TempDir()
			text := strings.Replace(strings.Replace(lentTablesModule, "%s", c.ends, 1), "%s", c.user, 1)
			for _, file := range strings.Split(text, "-- ")[1:] {
				path, body, _ := strings.Cut(file, " --\n")
				path = filepath.Join(dir, path)
				if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
					t.Fatal(err)
				}
				if err := os.WriteFile(path, []byte(body), 0o644); err != nil {
					t.Fatal(err)
				}
			}
			_, err := core.Load(dir, ".", "Text")
			if c.want == "" && err != nil || c.want != "" && (err == nil || !strings.Contains(err.Error(), c.want)) {
				t.Errorf("got %v, want %q", err, c.want)
			}
		})
	}
}
