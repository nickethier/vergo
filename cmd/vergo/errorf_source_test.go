package main

import (
	"errors"
	"fmt"
	"go/ast"
	"go/parser"
	"slices"
	"strings"
	"testing"
)

// Vergo assumes that the message of an error from fmt.Errorf is the text that
// fmt.Sprintf writes for the same format, with %w in place of %v. This test shows
// that both run the same code, doPrintf, and that %w and %v differ in two places
// only:
//
//   - doPrintf notes the position of an argument for %w. Only errorf reads it, after
//     the text is complete.
//   - handleMethods goes on with %v if the argument is an error. If it is not, or in
//     Sprintf, it writes %!w(...). printArg passes every error on to handleMethods,
//     except nil, for which it writes <nil> for %v and %!w(<nil>) for %w.
//
// What doPrintf writes is still an assumption.
func TestErrorfSource(t *testing.T) {
	requireGoSource(t, goDeclarations(t, "fmt/errors.go"), map[string]string{
		"Errorf": `func Errorf(format string, a ...any) (err error) {
			if err = errorf(format, a...); err != nil {
				return err
			}
			return errors.New(format)
		}`,
		// Without arguments and without a %, the text is the format itself. So it is
		// in doPrintf, which copies everything up to the next %.
		"errorf": `func errorf(format string, a ...any) error {
			if len(a) == 0 && stringslite.IndexByte(format, '%') == -1 {
				return nil
			}
			p := newPrinter()
			p.wrapErrs = true
			p.doPrintf(format, a)
			s := string(p.buf)
			var err error
			switch len(p.wrappedErrs) {
			case 0:
				err = errors.New(s)
			case 1:
				w := &wrapError{msg: s}
				w.err, _ = a[p.wrappedErrs[0]].(error)
				err = w
			default:
				if p.reordered {
					slices.Sort(p.wrappedErrs)
				}
				var errs []error
				for i, argNum := range p.wrappedErrs {
					if i > 0 && p.wrappedErrs[i-1] == argNum {
						continue
					}
					if e, ok := a[argNum].(error); ok {
						errs = append(errs, e)
					}
				}
				err = &wrapErrors{s, errs}
			}
			p.free()
			return err
		}`,
		"wrapError":        `type wrapError struct { msg string; err error }`,
		"wrapError.Error":  `func (e *wrapError) Error() string { return e.msg }`,
		"wrapErrors":       `type wrapErrors struct { msg string; errs []error }`,
		"wrapErrors.Error": `func (e *wrapErrors) Error() string { return e.msg }`,
	})
	found := goDeclarations(t, "fmt/print.go", "fmt/format.go")
	requireGoSource(t, found, map[string]string{
		"Sprintf": `func Sprintf(format string, a ...any) string {
			p := newPrinter()
			p.doPrintf(format, a)
			s := string(p.buf)
			p.free()
			return s
		}`,
		"newPrinter": `func newPrinter() *pp {
			p := ppFree.Get().(*pp)
			p.panicking = false
			p.erroring = false
			p.wrapErrs = false
			p.fmt.init(&p.buf)
			return p
		}`,
	})

	// Take the known code for %w out, and see that nothing else asks for it.
	block := func(code string) string {
		e, err := parser.ParseExpr("func() {" + code + "}")
		if err != nil {
			t.Fatal(err)
		}
		return goTree(&ast.BlockStmt{List: e.(*ast.FuncLit).Body.List})
	}
	note := block(`p.wrappedErrs = append(p.wrappedErrs, argNum); fallthrough`)
	var goOn []string
	for _, args := range []string{"verb", "arg, value, verb"} { // Go 1.26, Go 1.27
		arg := "arg"
		if args == "verb" {
			arg = "p.arg"
		}
		goOn = append(goOn, block(`if verb == 'w' {
			_, ok := `+arg+`.(error)
			if !ok || !p.wrapErrs {
				p.badVerb(`+args+`)
				return true
			}
			verb = 'v'
		}`))
	}
	isW := func(e ast.Expr) bool { l, ok := e.(*ast.BasicLit); return ok && l.Value == "'w'" }
	// verbOf returns the verb of a clause: case 'w' or case verb == 'w'.
	verbOf := func(s ast.Stmt) string {
		c, ok := s.(*ast.CaseClause)
		if !ok || len(c.List) != 1 {
			return ""
		}
		e := c.List[0]
		if b, ok := e.(*ast.BinaryExpr); ok && isIdent(b.X, "verb") {
			e = b.Y
		}
		if l, ok := e.(*ast.BasicLit); ok {
			return l.Value
		}
		return ""
	}
	clauses, tests := 0, 0
	for _, name := range []string{"pp.doPrintf", "pp.handleMethods"} {
		if found[name] == nil {
			t.Fatalf("fmt has no %s", name)
		}
		ast.Inspect(found[name], func(n ast.Node) bool {
			b, ok := n.(*ast.BlockStmt)
			if !ok {
				return true
			}
			b.List = slices.DeleteFunc(slices.Clone(b.List), func(s ast.Stmt) bool {
				if _, isIf := s.(*ast.IfStmt); name != "pp.handleMethods" || !isIf {
					return false
				}
				known := slices.Contains(goOn, goTree(&ast.BlockStmt{List: []ast.Stmt{s}}))
				if known {
					tests++
				}
				return known
			})
			for i := 0; i+1 < len(b.List); i++ {
				if c, ok := b.List[i].(*ast.CaseClause); ok && name == "pp.doPrintf" && verbOf(c) == "'w'" && verbOf(b.List[i+1]) == "'v'" &&
					goTree(&ast.BlockStmt{List: c.Body}) == note {
					b.List = slices.Delete(slices.Clone(b.List), i, i+1)
					clauses++
				}
			}
			return true
		})
	}
	if clauses != 2 || tests != 1 {
		t.Errorf("found %d clauses for %%w in doPrintf, not 2, and %d tests in handleMethods, not 1", clauses, tests)
	}
	for name, n := range found {
		if name == "pp" || name == "newPrinter" || name == "pp.free" {
			continue // the fields, and where they become empty
		}
		ast.Inspect(n, func(n ast.Node) bool {
			if e, ok := n.(ast.Expr); ok && (isW(e) || isIdent(e, "wrapErrs") || isIdent(e, "wrappedErrs")) {
				t.Errorf("fmt.%s has other code for %%w", name)
			}
			return true
		})
	}
}

type valueError struct{ n int }

func (e valueError) Error() string { return fmt.Sprint("value ", e.n) }

func TestErrorfMatchesSprintf(t *testing.T) {
	plain := errors.New("50% of it")
	arguments := []any{nil, plain, fmt.Errorf("a %w b", plain), valueError{3}, &valueError{4}, "text", 7}
	formats := []string{"", "x", "100%%", "%w", "a %w: %w", "%w%s", "%d %w", "[%w]%%%v"}
	for _, format := range formats {
		verbs := strings.Count(strings.ReplaceAll(format, "%%", ""), "%")
		for i := range arguments {
			for j := range arguments {
				args := []any{arguments[i], arguments[j]}[:verbs]
				wrong := false
				for k, part := range strings.Split(strings.ReplaceAll(format, "%%", ""), "%")[1:] {
					if _, isErr := args[k].(error); part[0] == 'w' && !isErr {
						wrong = true // writes %!w(...)
					}
				}
				if wrong {
					continue
				}
				got, want := fmt.Errorf(format, args...).Error(), fmt.Sprintf(strings.ReplaceAll(format, "%w", "%v"), args...)
				if got != want {
					t.Errorf("Errorf(%q, %v) has the message %q, and Sprintf writes %q", format, args, got, want)
				}
			}
		}
	}
	if got := fmt.Errorf("%w", nil).Error(); got != "%!w(<nil>)" {
		t.Errorf("a nil error gives %q", got)
	}
}
