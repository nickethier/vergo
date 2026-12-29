package logs

import (
	"errors"
	"fmt"
	"log"
	"log/slog"
	"strings"
)

// Functions that write to a log, and searches for a text that is not a constant.

type level int

func (l level) String() string { return "level " + string(rune('a'+l&7)) }

type shelf struct {
	logger *slog.Logger
	old    *log.Logger
	lists  map[string][]int
	n      int
}

func newShelf(l *slog.Logger) *shelf { return &shelf{logger: l, lists: map[string][]int{}} }
func (s *shelf) add(k string, n int) error {
	if n < 0 {
		log.Printf("bad %d for %q", n, k)
		return errors.New("bad")
	}
	s.logger.Info("add", "key", k, "n", n)
	s.lists[k] = append(s.lists[k], n)
	s.n++
	return nil
}
func (s *shelf) size(k string) int {
	if s.logger != nil {
		s.logger.Debug("size " + k)
	}
	return len(s.lists[k])
}

func Add(k string, n int) (int, bool) {
	s := newShelf(slog.Default())
	err := s.add(k, n)
	s.add("b", 3)
	return s.size(k)*10 + s.n, err == nil
}
func NilLogger(k string, n int) int {
	s := newShelf(nil)
	if n > 3 {
		s.add(k, n)
	}
	return s.size(k)
}
func NilOld(n int) int {
	s := newShelf(nil)
	if n > 5 {
		s.old.Print(n)
	}
	return n
}
func Sum(xs []int) int {
	n := 0
	for i, x := range xs {
		log.Printf("%d: %d", i, x)
		if x < 0 {
			slog.Warn("low", "x", x)
			continue
		}
		n += x
	}
	return n
}
func Panics(xs []int, i int) int {
	log.Println("element", xs[i])
	return xs[0]
}
func Level(n int) int                  { log.Print(level(n), n); return n + 1 }
func Failed(n int) error               { err := fmt.Errorf("n is %d", n); log.Println("failed:", err); return err }
func Text(a, b string) string          { m := a + b; slog.Error(m, "same", a == b); return m }
func Parts(s, sep string) int          { return len(strings.Split(s, sep)) }
func PartsList(s, sep string) []string { return strings.Split(s, sep) }
func Three(s, sep string) []string     { return strings.SplitN(s, sep, 3) }
func Has(s, t string) bool             { return strings.Contains(s, t) }
func At(s, t string) int               { return strings.Index(s, t) }
func Self(s string) (int, int)         { return strings.Index(s, s), strings.Index(s, s+"a") }
func Count(s, t string) int            { return strings.Count(s, t) }
func Cut(s, t string) (string, string, bool) {
	return strings.Cut(s, t)
}
func Replace(s, t string) string  { return strings.ReplaceAll(s, t, "-") }
func Replaced(s, t string) string { return strings.Replace(s, "a", t, 2) }
func Prefix(s, t string) string   { return strings.TrimPrefix(s, t) + strings.TrimSuffix(s, t) }
func Joined(s, t string) bool     { return strings.Join(strings.Split(s, t), t) == s }
func Short(s string, n int) int {
	t := "abc"[:n&3]
	return strings.Index(s+"abc", t)
}
