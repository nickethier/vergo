package core_test

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const loggingSource = `package p

import (
	"log"
	"log/slog"
	"strings"
)

type loud struct{ n int }
func (l loud) LogValue() slog.Value { return slog.Value{} }
type noisy struct{ n int }
func (n noisy) String() string { hits++; return "" }
var hits int

func plain(x int) int { log.Printf("x is %d", x); return x }
func info(x int) int { slog.Info("x", "x", x); return x }
func logger(l *slog.Logger, x int) int { l.Info("x", "x", x); return x }
func old(l *log.Logger, x int) int { l.Println(x); return x }
func standard(x int) int { log.Default().Print(x); return x }
func value(x int) int { slog.Info("x", "x", loud{x}); return x }
func list(xs []int) int { slog.Info("x", "x", xs); return len(xs) }
func text(x int) int { log.Print(noisy{x}); return x }
func passed(vs ...any) int { log.Print(vs...); return len(vs) }
func unknown(v any) int { log.Print(v); return 1 }
func fatal(x int) int { log.Fatal(x); return x }
func variable(s, t string) int { return strings.Index(s, t) }
func fixed(s string) int { return strings.Index(s, "ab") }
`

// A log has no place in the model, and the report says so. A nil logger panics.
func TestLogging(t *testing.T) {
	t.Setenv("GOWORK", "off")
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module example.com/p\n\ngo 1.26\n", "p.go": loggingSource} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	seven := core.Value{Word: 7}
	for _, c := range []struct {
		name string
		args []core.Value
		want core.ExecutionStatus
	}{
		{"plain", []core.Value{seven}, core.Returned},
		{"info", []core.Value{seven}, core.Returned},
		{"standard", []core.Value{seven}, core.Returned},
		{"logger", []core.Value{{Word: 1}, seven}, core.Returned},
		{"logger", []core.Value{{}, seven}, core.Panicked},
		{"old", []core.Value{{Word: 1}, seven}, core.Returned},
		{"old", []core.Value{{}, seven}, core.Panicked},
	} {
		p, err := core.Load(dir, ".", c.name)
		if err != nil {
			t.Errorf("%s: %v", c.name, err)
			continue
		}
		got, err := core.Execute(p, c.args)
		if err != nil || got.Status != c.want || c.want == core.Returned && got.Results[0].Word != 7 {
			t.Errorf("%s %v: got %+v %v", c.name, c.args, got, err)
		}
		if text := fmt.Sprint(core.ModelAssumptions([]*core.Program{p})); !strings.Contains(text, "writes to a log") {
			t.Errorf("%s: assumptions %s", c.name, text)
		}
	}
	for name, want := range map[string]string{
		"value":   "LogValue method",
		"list":    "gets a slice",
		"text":    "String method",
		"passed":  "with a slice of arguments",
		"unknown": "argument",
		"fatal":   "",
	} {
		if _, err := core.Load(dir, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
	for name, want := range map[string]string{"variable": "a text that is not a constant with strings.Index", "fixed": "a fixed text of two or more bytes"} {
		p, err := core.Load(dir, ".", name)
		if err != nil {
			t.Fatal(err)
		}
		if text := fmt.Sprint(core.ModelAssumptions([]*core.Program{p})); !strings.Contains(text, want) {
			t.Errorf("%s: assumptions %s", name, text)
		}
	}
}
