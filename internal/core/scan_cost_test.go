package core

import (
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"
)

// The work for one function must not grow with the size of the module. Memory
// stands in for time here, because it hardly changes from run to run.
func TestScanCost(t *testing.T) {
	if testing.Short() {
		t.Skip("scans two generated modules")
	}
	const small, large = 20, 80
	a, b := scanMemory(t, small, sharedShapes), scanMemory(t, large, sharedShapes)
	perFunction := (b - a) / (large - small)
	t.Logf("%d functions: %d MB, %d functions: %d MB, %d KB for each more", small, a>>20, large, b>>20, perFunction>>10)
	if limit := uint64(3 << 20); perFunction > limit {
		t.Errorf("each more function takes %d KB, want at most %d KB. Something that vergo scan can work out once is probably worked out for each function again", perFunction>>10, limit>>10)
	}
}

// Vergo tries a method that it cannot model in many ways. It must not repeat an
// attempt that can only fail as before, which made these methods take twice this.
func TestRefusedScanCost(t *testing.T) {
	if testing.Short() {
		t.Skip("scans two generated modules")
	}
	const small, large = 5, 20
	a, b := scanMemory(t, small, refusedMethods), scanMemory(t, large, refusedMethods)
	perFunction := (b - a) / (large - small)
	t.Logf("%d methods: %d MB, %d methods: %d MB, %d KB for each more", small, a>>20, large, b>>20, perFunction>>10)
	if limit := uint64(12 << 20); perFunction > limit {
		t.Errorf("each more method takes %d KB, want at most %d KB. Vergo probably repeats attempts to model it", perFunction>>10, limit>>10)
	}
}

// refusedMethods has n methods that read maps, maps of maps and interfaces from
// their receiver, and that Vergo refuses.
func refusedMethods(n int) string {
	var s strings.Builder
	s.WriteString(`package many

import (
	"fmt"
	"strings"
)

type Source interface{ Read(name string) (any, bool) }

type Config struct {
	name     string
	source   Source
	config   map[string]any
	defaults map[string]any
	aliases  map[string]string
	nested   map[string]map[string]string
	watch    func(string)
}

func (c *Config) find(key string) any {
	key = strings.ToLower(key)
	if name, ok := c.aliases[key]; ok {
		key = name
	}
	if x, ok := c.source.Read(key); ok {
		return x
	}
	if x, ok := c.config[key]; ok {
		return x
	}
	return c.defaults[key]
}

func text(x any) string {
	switch x := x.(type) {
	case string:
		return x
	case []string:
		return strings.Join(x, ",")
	case fmt.Stringer:
		return x.String()
	}
	return fmt.Sprint(x)
}
`)
	for i := range n {
		fmt.Fprintf(&s, `
func (c *Config) Get%[1]d(key string) string {
	for _, part := range strings.Split(key, ".") {
		if x := c.find(part); x != nil {
			c.nested[part][key] = text(x)
			c.watch(part)
		}
	}
	return c.nested[key][c.name] + "%[1]d"
}
`, i)
	}
	return s.String()
}

// sharedShapes has n functions that use an interface with known types, a lock and
// package fmt, and n methods.
func sharedShapes(n int) string {
	var s strings.Builder
	s.WriteString(`package many

import (
	"fmt"
	"sync"
)

type Shape interface {
	Area(scale int) int
	shape()
}

type Store struct {
	mu   sync.Mutex
	last map[string]int
}

func (s *Store) put(name string, n int) {
	s.mu.Lock()
	defer s.mu.Unlock()
	s.last[name] = n
}

type Square struct{ side int }

func (s Square) shape() {}

func (s Square) Area(scale int) int { return s.side * scale }

type Point struct{}

func (Point) shape() {}

func (Point) Area(int) int { return 0 }

func describe(s Shape, n int) string {
	return fmt.Sprintf("%v %d", s, s.Area(n))
}
`)
	for i := range n {
		fmt.Fprintf(&s, `
type Other%[1]d struct{ side int }

func (o Other%[1]d) Area(scale int) int { return o.side*scale + %[1]d }

func Use%[1]d(store *Store, s Shape, n int) (string, error) {
	if n < %[1]d {
		return "", fmt.Errorf("%%d is less than %[1]d", n)
	}
	store.put("use", s.Area(n))
	return describe(s, n), nil
}
`, i)
	}
	return s.String()
}

// scanMemory returns how many bytes a scan of the module with source(n) allocates.
func scanMemory(t *testing.T, n int, source func(int) string) uint64 {
	dir := t.TempDir()
	for name, text := range map[string]string{"go.mod": "module example.org/many\n\ngo 1.26\n", "many.go": source(n)} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	report, err := Discover(dir, ".")
	if err != nil {
		t.Fatal(err)
	}
	if got := report.Stats.Candidates + report.Stats.Blocked; got < n {
		t.Fatalf("scan looked at %d functions, want at least %d", got, n)
	}
	return report.Stats.AllocatedBytes
}
