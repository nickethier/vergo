package main

import (
	"os"
	"strings"

	"github.com/nickethier/vergo/internal/check"
)

// locate adds the author's file and position to messages about generated
// modules. Generation moves imports, adds a namespace or a theorem header, and
// indents a tactic body.
func locate(ds []check.Diagnostic, ms []check.Module, files map[string]string) {
	for i := range ds {
		d := &ds[i]
		path := files[d.Module]
		if path == "" {
			continue
		}
		data, err := os.ReadFile(path)
		if err != nil {
			continue
		}
		for _, m := range ms {
			if m.Name != d.Module {
				continue
			}
			if line, column, ok := authoredPosition(string(data), m.Source, d.Line, d.Column); ok {
				d.Source = &check.Position{File: path, Line: line, Column: column}
			}
		}
	}
}

// authoredPosition finds the one shift that lines up everything after the
// author's imports with the generated module. It reports false rather than
// guess when the text does not line up.
func authoredPosition(authored, generated string, line, column int) (int, int, bool) {
	src := strings.Split(strings.TrimRight(authored, " \t\r\n"), "\n")
	gen := strings.Split(generated, "\n")
	first := 0
	for i, text := range src {
		if strings.HasPrefix(strings.TrimSpace(text), "import ") {
			first = i + 1
		}
	}
	for first < len(src) && strings.TrimSpace(src[first]) == "" {
		first++
	}
	if first == len(src) || line < 1 || line > len(gen) {
		return 0, 0, false
	}
	found, shift := 0, 0
	for s := -first; s+len(src) <= len(gen); s++ {
		same := true
		for i := first; i < len(src) && same; i++ {
			same = strings.TrimSpace(src[i]) == strings.TrimSpace(gen[i+s])
		}
		if same {
			found, shift = found+1, s
		}
	}
	at := line - 1 - shift
	if found != 1 || at < first || at >= len(src) {
		return 0, 0, false
	}
	indent := func(s string) int { return len(s) - len(strings.TrimLeft(s, " \t")) }
	return at + 1, max(0, column-indent(gen[line-1])+indent(src[at])), true
}
