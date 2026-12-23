package main

import (
	"bufio"
	"bytes"
	"cmp"
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"go/scanner"
	"go/token"
	"io"
	"os"
	"os/exec"
	"path"
	"slices"
	"strings"
	"unicode"
	"unicode/utf8"
)

// ruleKey names a rule without its file or line, so moving a rule within its
// package is not a change.
type ruleKey struct {
	Dir      string // relative to the module root, "." for the root itself
	External bool   // in the package's external _test package
	Name     string
}

type ruleSource struct {
	File string // relative to the module root
	Line int
	Doc  string
	// text is the rule without comments and layout. uses holds the same for
	// every declaration in test files that the rule reaches, by name.
	text string
	uses map[string]string
}

type ruleChange struct {
	Key    ruleKey
	Source ruleSource // from the base for a removed rule
	// Kind is added, changed, helper or removed. A helper change is in test
	// code that the rule uses, which Helpers names.
	Kind    string
	Helpers []string
}

// compareRules lists what a pull request does to the rules themselves. A rule
// can also be weakened through the test helpers it calls, so they count too.
func compareRules(base, head map[ruleKey]ruleSource) []ruleChange {
	var out []ruleChange
	for key, now := range head {
		was, ok := base[key]
		change := ruleChange{Key: key, Source: now}
		switch {
		case !ok:
			change.Kind = "added"
		case was.text != now.text:
			change.Kind = "changed"
		default:
			for name, text := range now.uses {
				if was.uses[name] != text {
					change.Helpers = append(change.Helpers, name)
				}
			}
			for name := range was.uses {
				if _, ok := now.uses[name]; !ok {
					change.Helpers = append(change.Helpers, name)
				}
			}
			if len(change.Helpers) == 0 {
				continue
			}
			slices.Sort(change.Helpers)
			change.Kind = "helper"
		}
		out = append(out, change)
	}
	for key, was := range base {
		if _, ok := head[key]; !ok {
			out = append(out, ruleChange{Key: key, Source: was, Kind: "removed"})
		}
	}
	order := []string{"removed", "changed", "helper", "added"}
	slices.SortFunc(out, func(a, b ruleChange) int {
		return cmp.Or(
			cmp.Compare(slices.Index(order, a.Kind), slices.Index(order, b.Kind)),
			cmp.Compare(a.Source.File, b.Source.File), cmp.Compare(a.Source.Line, b.Source.Line), cmp.Compare(a.Key.Name, b.Key.Name))
	})
	return out
}

type repository struct{ dir string } // the module root

func (r repository) git(stdin io.Reader, args ...string) ([]byte, error) {
	// In a container job the checkout can belong to another user.
	cmd := exec.Command("git", append([]string{"-c", "safe.directory=*", "-C", r.dir}, args...)...)
	cmd.Stdin = stdin
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("git %s: %w: %s", args[0], err, strings.TrimSpace(stderr.String()))
	}
	return out, nil
}

func (r repository) has(rev string) bool {
	_, err := r.git(nil, "rev-parse", "--quiet", "--verify", rev+"^{commit}")
	return err == nil
}

// prefix is the module root relative to the repository, "" or ending in "/".
func (r repository) prefix() (string, error) {
	out, err := r.git(nil, "rev-parse", "--show-prefix")
	return strings.TrimSuffix(string(out), "\n"), err
}

// base finds the commit that a pull request is compared with. merge is the
// commit that GitHub checks out by default, a merge of the pull request into
// its base branch. tip is that branch in the event, for other checkouts.
func (r repository) base(merge, tip string) (string, error) {
	head, err := r.git(nil, "rev-parse", "HEAD")
	if err != nil {
		return "", err
	}
	switch {
	case strings.TrimSpace(string(head)) == merge && r.has("HEAD^2"):
		return "HEAD^1", nil
	case tip != "" && r.has(tip):
		if out, err := r.git(nil, "merge-base", "HEAD", tip); err == nil {
			return strings.TrimSpace(string(out)), nil
		}
	}
	return "", errors.New("the base branch is not in the checkout. Set `fetch-depth: 2` on actions/checkout to see them")
}

// rules reads the rules of the module at a commit. It only parses the files.
func (r repository) rules(rev string) (map[ruleKey]ruleSource, error) {
	prefix, err := r.prefix()
	if err != nil {
		return nil, err
	}
	out, err := r.git(nil, "ls-tree", "--full-tree", "-r", "-z", "--name-only", rev)
	if err != nil {
		return nil, err
	}
	var names []string
	nested := map[string]bool{}
	for name := range strings.SplitSeq(string(out), "\x00") {
		switch {
		case strings.Contains(name, "\n"):
		case strings.HasSuffix(name, "_test.go"):
			names = append(names, name)
		case path.Base(name) == "go.mod" && name != "":
			nested[path.Dir(name)] = true
		}
	}
	names = slices.DeleteFunc(names, func(name string) bool {
		// The same directories that ./... leaves out.
		if strings.HasPrefix(path.Base(name), ".") || strings.HasPrefix(path.Base(name), "_") {
			return true
		}
		for dir := path.Dir(name); dir+"/" != prefix && dir != "."; dir = path.Dir(dir) {
			b := path.Base(dir)
			if b == "testdata" || b == "vendor" || strings.HasPrefix(b, ".") || strings.HasPrefix(b, "_") || nested[dir] {
				return true
			}
		}
		return !strings.HasPrefix(name, prefix)
	})
	files, err := r.read(rev, names)
	if err != nil {
		return nil, err
	}
	type pkg struct {
		dir      string
		external bool
	}
	packages := map[pkg]*testPackage{}
	for i, name := range names {
		fset := token.NewFileSet()
		file, _ := parser.ParseFile(fset, name, files[i], parser.ParseComments|parser.SkipObjectResolution)
		if file == nil || file.Name == nil {
			continue // Vergo reports code that does not compile
		}
		rel := strings.TrimPrefix(name, prefix)
		key := pkg{path.Dir(rel), strings.HasSuffix(file.Name.Name, "_test")}
		if packages[key] == nil {
			packages[key] = &testPackage{decls: map[string]*testDecl{}}
		}
		packages[key].add(fset, file, rel, files[i])
	}
	rules := map[ruleKey]ruleSource{}
	for key, p := range packages {
		for name, d := range p.decls {
			if d.rule {
				rules[ruleKey{key.dir, key.external, name}] = ruleSource{File: d.file, Line: d.line, Doc: d.doc, text: d.text, uses: p.uses(name)}
			}
		}
	}
	return rules, nil
}

// read returns the contents of files at a commit.
func (r repository) read(rev string, names []string) ([][]byte, error) {
	if len(names) == 0 {
		return nil, nil
	}
	var in strings.Builder
	for _, name := range names {
		fmt.Fprintf(&in, "%s:%s\n", rev, name)
	}
	out, err := r.git(strings.NewReader(in.String()), "cat-file", "--batch")
	if err != nil {
		return nil, err
	}
	files := make([][]byte, len(names))
	b := bufio.NewReader(bytes.NewReader(out))
	for i, name := range names {
		header, err := b.ReadString('\n')
		if err != nil {
			return nil, err
		}
		var id, kind string
		var size int
		if _, err := fmt.Sscan(header, &id, &kind, &size); err != nil {
			return nil, fmt.Errorf("git cat-file %s: unexpected %q", name, header)
		}
		files[i] = make([]byte, size)
		if _, err := io.ReadFull(b, files[i]); err != nil {
			return nil, err
		}
		if _, err := b.ReadByte(); err != nil {
			return nil, err
		}
	}
	return files, nil
}

// testPackage holds the package-level declarations in one package's test
// files. A method is listed as "." and its name, because a call does not show
// its type without type checking.
type testPackage struct{ decls map[string]*testDecl }

type testDecl struct {
	file, doc, text string
	line            int
	rule            bool
	names           []string // declarations it may refer to
}

func (p *testPackage) add(fset *token.FileSet, file *ast.File, name string, src []byte) {
	record := func(id *ast.Ident, key string, node ast.Node, doc *ast.CommentGroup, rule bool) {
		at := fset.PositionFor(id.Pos(), false)
		from, to := fset.PositionFor(node.Pos(), false).Offset, fset.PositionFor(node.End(), false).Offset
		d := &testDecl{file: name, line: at.Line, doc: strings.TrimSpace(doc.Text()), text: codeOnly(src[from:min(to, len(src))]), rule: rule}
		var names []string
		var collect func(ast.Node) bool
		collect = func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.SelectorExpr:
				names = append(names, "."+n.Sel.Name)
				ast.Inspect(n.X, collect)
				return false
			case *ast.Ident:
				names = append(names, n.Name)
			}
			return true
		}
		ast.Inspect(node, collect)
		d.names = names
		// Build constraints and blank names can repeat a declaration.
		if old := p.decls[key]; old != nil {
			texts := []string{old.text, d.text}
			slices.Sort(texts)
			old.text = strings.Join(texts, "\n")
			old.names = append(old.names, d.names...)
			return
		}
		p.decls[key] = d
	}
	for _, node := range file.Decls {
		switch node := node.(type) {
		case *ast.FuncDecl:
			key := node.Name.Name
			if node.Recv != nil {
				key = "." + key
			}
			record(node.Name, key, node, node.Doc, node.Recv == nil && isRuleName(node.Name.Name))
		case *ast.GenDecl:
			for _, spec := range node.Specs {
				switch spec := spec.(type) {
				case *ast.TypeSpec:
					record(spec.Name, spec.Name.Name, spec, nil, false)
				case *ast.ValueSpec:
					// A constant can take its value from the lines above it.
					var whole ast.Node = spec
					if node.Tok == token.CONST {
						whole = node
					}
					for _, id := range spec.Names {
						record(id, id.Name, whole, nil, false)
					}
				}
			}
		}
	}
}

func (p *testPackage) uses(rule string) map[string]string {
	found := map[string]string{}
	seen := map[string]bool{rule: true}
	for next := []string{rule}; len(next) != 0; {
		d := p.decls[next[0]]
		next = next[1:]
		for _, name := range d.names {
			if used := p.decls[name]; used != nil && !seen[name] && name != "_" {
				seen[name] = true
				found[strings.TrimPrefix(name, ".")] += used.text
				next = append(next, name)
			}
		}
	}
	return found
}

// codeOnly removes comments and layout, so that neither counts as a change.
func codeOnly(src []byte) string {
	var s scanner.Scanner
	fset := token.NewFileSet()
	s.Init(fset.AddFile("", -1, len(src)), src, nil, 0)
	var out strings.Builder
	held := "" // a separator, which means nothing at the end of a list or block
	for {
		_, tok, lit := s.Scan()
		switch tok {
		case token.EOF:
			return out.String()
		case token.SEMICOLON, token.COMMA:
			held = tok.String() + " "
			continue
		case token.RPAREN, token.RBRACE, token.RBRACK:
			held = ""
		}
		out.WriteString(held + cmp.Or(lit, tok.String()) + " ")
		held = ""
	}
}

// isRuleName matches core.isRuleName.
func isRuleName(name string) bool {
	rest, ok := strings.CutPrefix(name, "Rule")
	first, _ := utf8.DecodeRuneInString(rest)
	return ok && rest != "" && !unicode.IsLower(first)
}

func moduleRoot(dir string) (string, error) {
	for {
		if _, err := os.Stat(path.Join(dir, "go.mod")); err == nil {
			return dir, nil
		}
		next := path.Dir(dir)
		if next == dir {
			return "", errors.New("no go.mod found")
		}
		dir = next
	}
}
