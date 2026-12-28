package main

import (
	"go/ast"
	"go/token"
	"os/exec"
	"path"
	"path/filepath"
	"strings"
	"testing"
)

// Vergo assumes that the Error method of an error of strconv always returns and
// changes nothing. The proof of strconv.Quote covers the one call in it that does
// real work. This test shows that nothing else is left: the method joins texts,
// and the error inside comes from errors.New, whose Error method returns a field.
func TestNumErrorSource(t *testing.T) {
	root, err := exec.Command("go", "env", "GOROOT").Output()
	if err != nil {
		t.Fatal(err)
	}
	matches, err := filepath.Glob(filepath.Join(strings.TrimSpace(string(root)), "src", "strconv", "*.go"))
	if err != nil {
		t.Fatal(err)
	}
	var files []string
	for _, file := range matches {
		if !strings.HasSuffix(file, "_test.go") {
			files = append(files, path.Join("strconv", filepath.Base(file)))
		}
	}
	found := goDeclarations(t, files...)
	known := map[string]string{
		"NumError": `type NumError struct {
			Func string
			Num  string
			Err  error
		}`,
		"NumError.Error": `func (e *NumError) Error() string {
			return "strconv." + e.Func + ": " + "parsing " + Quote(e.Num) + ": " + e.Err.Error()
		}`,
		"ErrRange":  `var ErrRange = errors.New("value out of range")`,
		"ErrSyntax": `var ErrSyntax = errors.New("invalid syntax")`,
		"syntaxError": `func syntaxError(fn, str string) *NumError {
			return &NumError{fn, stringslite.Clone(str), ErrSyntax}
		}`,
		"rangeError": `func rangeError(fn, str string) *NumError {
			return &NumError{fn, stringslite.Clone(str), ErrRange}
		}`,
		"baseError": `func baseError(fn, str string, base int) *NumError {
			return &NumError{fn, stringslite.Clone(str), errors.New("invalid base " + Itoa(base))}
		}`,
		"bitSizeError": `func bitSizeError(fn, str string, bitSize int) *NumError {
			return &NumError{fn, stringslite.Clone(str), errors.New("invalid bit size " + Itoa(bitSize))}
		}`,
	}
	requireGoSource(t, found, known)
	requireGoSource(t, goDeclarations(t, "errors/errors.go"), map[string]string{
		"New":               `func New(text string) error { return &errorString{text} }`,
		"errorString":       `type errorString struct { s string }`,
		"errorString.Error": `func (e *errorString) Error() string { return e.s }`,
	})

	// No other code of the package makes a NumError, or changes one or the two
	// package variables.
	for name, n := range found {
		if known[name] != "" {
			continue
		}
		ast.Inspect(n, func(n ast.Node) bool {
			switch n := n.(type) {
			case *ast.CompositeLit:
				if isIdent(n.Type, "NumError") {
					t.Errorf("strconv.%s makes a NumError", name)
				}
			case *ast.CallExpr:
				if isIdent(n.Fun, "new") && isIdent(n.Args[0], "NumError") {
					t.Errorf("strconv.%s makes a NumError", name)
				}
			case *ast.UnaryExpr:
				if n.Op == token.AND && (isIdent(n.X, "ErrRange") || isIdent(n.X, "ErrSyntax")) {
					t.Errorf("strconv.%s takes the address of an error variable", name)
				}
			case *ast.AssignStmt:
				for _, x := range n.Lhs {
					field, ok := x.(*ast.SelectorExpr)
					if isIdent(x, "ErrRange") || isIdent(x, "ErrSyntax") || ok && field.Sel.Name == "Err" {
						t.Errorf("strconv.%s changes an error", name)
					}
				}
			}
			return true
		})
	}
}
