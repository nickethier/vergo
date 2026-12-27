package main

import (
	"fmt"
	"go/ast"
	"go/parser"
	"math/rand/v2"
	"slices"
	"strings"
)

const (
	repairRounds = 4
	repairTries  = 2 // deletions of each function that a round tries
	leastSize    = 2 // statements of a function worth comparing
)

// repair deletes statements from functions until Vergo accepts them. It returns
// the accepted ones.
func (h hunt) repair(c *checker, srcs []string, r *rand.Rand) ([]string, error) {
	srcs, err := c.settle(srcs)
	if err != nil {
		return nil, err
	}
	var done []string
	tries := make([][]string, len(srcs))
	for i, src := range srcs {
		tries[i] = []string{src}
	}
	for round := range repairRounds + 1 {
		ms, err := h.refusals(slices.Concat(tries...))
		if err != nil {
			return nil, err
		}
		var next [][]string
		for _, try := range tries {
			refused := ms[:len(try)]
			ms = ms[len(try):]
			best := -1
			for i, m := range refused {
				if m != nil && m.refused == "" && (best < 0 || len(try[i]) > len(try[best])) {
					best = i
				}
			}
			if best >= 0 {
				done = append(done, try[best])
				continue
			}
			best = slices.IndexFunc(refused, func(m *model) bool { return m != nil })
			if best < 0 || round == repairRounds {
				continue
			}
			t, err := c.tree(try[best])
			if err != nil {
				return nil, err
			}
			next = append(next, t.repairs(refused[best], r))
		}
		var flat []string
		for _, try := range next {
			flat = append(flat, try...)
		}
		if flat, err = c.settle(flat); err != nil {
			return nil, err
		}
		tries = nil
		for _, try := range next {
			some := flat[:len(try)]
			flat = flat[len(try):]
			for i, src := range some {
				if src != "" && c.size(src) < leastSize || slices.Contains(some[:i], src) {
					some[i] = ""
				}
			}
			tries = append(tries, some)
		}
	}
	return done, nil
}

// tree parses and checks one function.
func (c *checker) tree(src string) (*tree, error) {
	ts, _, err := c.check([]string{src})
	if err != nil {
		return nil, err
	}
	return ts[0], nil
}

// size counts the statements before the last return statement.
func (c *checker) size(src string) int {
	t, err := c.tree(src)
	if err != nil {
		return 0
	}
	return len(t.statements()) - 1
}

// repairs returns variants without a statement that may cause a refusal.
func (t *tree) repairs(m *model, r *rand.Rand) []string {
	parts := t.parts()
	r.Shuffle(len(parts), func(i, j int) { parts[i], parts[j] = parts[j], parts[i] })
	suspect := t.suspects(m, parts)
	slices.SortStableFunc(parts, func(a, b part) int { return suspect(b) - suspect(a) })
	var out []string
	for _, p := range parts[:min(len(parts), repairTries)] {
		out = append(out, t.apply(p.edit))
	}
	return out
}

// suspects rates parts by how likely they cause a refusal.
func (t *tree) suspects(m *model, parts []part) func(part) int {
	var names []string
	var culprit ast.Node
	switch {
	case m.line == 0:
	case m.file == "prelude.go":
		names = append(names, preludeFunction(m.line))
	default:
		for _, p := range parts {
			if t.line(p.node) == m.line && (culprit == nil || p.node.End() <= culprit.End()) {
				culprit, names = p.node, p.declared()
			}
		}
	}
	return func(p part) int {
		switch {
		case p.node == culprit:
			return 2
		case len(names) != 0 && p.mentions(names):
			return 3
		}
		return 0
	}
}

// preludeFunction returns the name of the function at a line of the prelude.
func preludeFunction(line int) string {
	files := newFiles()
	f, err := parser.ParseFile(files, "", prelude, parser.SkipObjectResolution)
	if err != nil {
		panic(err)
	}
	for _, d := range f.Decls {
		if d, ok := d.(*ast.FuncDecl); ok && files.Position(d.Pos()).Line <= line && line <= files.Position(d.End()).Line {
			return d.Name.Name
		}
	}
	return ""
}

// refusals returns the rule model of each function on amd64, and nil for an
// empty one.
func (h hunt) refusals(srcs []string) ([]*model, error) {
	dir, err := h.tempDir()
	if err != nil {
		return nil, err
	}
	defer h.remove(dir)
	full, at := compact(srcs)
	out := make([]*model, len(srcs))
	if len(full) == 0 {
		return out, nil
	}
	if err := writePackage(dir, full); err != nil {
		return nil, err
	}
	setPlatform("amd64")
	pkg, fs, err := functions(dir)
	if err != nil {
		return nil, err
	}
	if err := writeRules(dir, pkg, fs); err != nil {
		return nil, err
	}
	ms, err := loadModels(dir, fs, "rule")
	for _, m := range ms {
		k := number(m.function.Name)
		out[at[k]] = m
		if m.file != "prelude.go" && m.file != fmt.Sprintf("f%d.go", k) {
			m.line = 0
		}
	}
	return out, err
}

// compact drops empty functions and names function k of the others Fk. It also
// says where they were.
func compact(srcs []string) (full []string, at []int) {
	for i, src := range srcs {
		if src != "" {
			full = append(full, rename(src, fmt.Sprintf("F%d", len(full))))
			at = append(at, i)
		}
	}
	return full, at
}

func number(name string) int {
	var k int
	fmt.Sscan(strings.TrimPrefix(name, "F"), &k)
	return k
}
