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
	a, b := scanMemory(t, small), scanMemory(t, large)
	perFunction := (b - a) / (large - small)
	t.Logf("%d functions: %d MB, %d functions: %d MB, %d KB for each more", small, a>>20, large, b>>20, perFunction>>10)
	if limit := uint64(3 << 20); perFunction > limit {
		t.Errorf("each more function takes %d KB, want at most %d KB. Something that vergo scan can work out once is probably worked out for each function again", perFunction>>10, limit>>10)
	}
}

// scanMemory returns how many bytes a scan of a module allocates in which n
// functions use an interface with known types, a lock and package fmt.
func scanMemory(t *testing.T, n int) uint64 {
	dir := t.TempDir()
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
	for name, text := range map[string]string{"go.mod": "module example.org/many\n\ngo 1.26\n", "many.go": s.String()} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	report, err := Discover(dir, ".")
	if err != nil {
		t.Fatal(err)
	}
	if got := report.Stats.Candidates + report.Stats.Blocked; got < 2*n {
		t.Fatalf("scan looked at %d functions, want at least %d", got, 2*n)
	}
	return report.Stats.AllocatedBytes
}
