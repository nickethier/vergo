package quint

import (
	"bytes"
	"fmt"
	"strings"
	"text/scanner"
)

// localImports follows Quint 0.35 importMod and instanceMod offline. Both
// "from" and "as" are legal identifiers, including within import names.
// Only the source clause of an import can introduce a dependency.
func localImports(data []byte) ([]string, error) {
	var p importParser
	p.data = data
	p.lex.Init(bytes.NewReader(data))
	p.lex.Mode = scanner.ScanIdents | scanner.ScanComments | scanner.SkipComments
	p.lex.Error = func(s *scanner.Scanner, msg string) {
		if p.err == nil {
			p.err = fmt.Errorf("%s: %s", s.Pos(), msg)
		}
	}
	// Quint permits whitespace and comments before the hashbang.
	p.next()
	if p.kind == '#' && p.lex.Peek() == '!' {
		for r := p.lex.Next(); r != '\n' && r != scanner.EOF; r = p.lex.Next() {
		}
		p.next()
	}
	var paths []string
	for p.kind != scanner.EOF && p.err == nil {
		if !p.take("import") {
			p.next()
			continue
		}
		if !p.head() {
			return nil, fmt.Errorf("%s: malformed Quint import near %q", p.lex.Position, p.text)
		}
		if p.take("from") {
			if p.kind != scanner.String {
				return nil, fmt.Errorf("%s: expected quoted import path after from", p.lex.Position)
			}
			// Quint appends .qnt even when the stem already ends in .qnt.
			stem := p.text[1 : len(p.text)-1]
			if stem == "" || strings.ContainsAny(stem, ":\\\r\n") || strings.HasPrefix(stem, "/") {
				return nil, fmt.Errorf("%s: unsupported Quint import %s", p.lex.Position, p.text)
			}
			paths = append(paths, stem+".qnt")
			p.next()
		}
		// A malformed suffix must never turn an external import into a
		// source-less reference to another module in the same file.
		switch p.text {
		case "", "}", ";", "const", "var", "assume", "val", "pure", "type", "def", "action",
			"run", "temporal", "nondet", "import", "export", "invariant", "observation":
		default:
			return nil, fmt.Errorf("%s: unexpected %q after Quint import", p.lex.Position, p.text)
		}
	}
	return paths, p.err
}

type importParser struct {
	lex  scanner.Scanner
	data []byte
	kind rune
	text string
	err  error
}

func (p *importParser) next() {
	p.kind = p.lex.Scan()
	p.text = p.lex.TokenText()
	// A declaration may immediately follow an integer (0x1import,
	// 1_2import). Go's ScanInts also interprets 0or as an octal prefix.
	if '0' <= p.kind && p.kind <= '9' {
		digits := "0123456789_"
		if p.kind == '0' && p.lex.Peek() == 'x' {
			p.lex.Next()
			digits += "abcdefABCDEF"
		}
		for strings.ContainsRune(digits, p.lex.Peek()) {
			p.lex.Next()
		}
		p.kind = scanner.Int
		p.text = string(p.data[p.lex.Offset:p.lex.Pos().Offset])
		return
	}
	if p.kind == ':' && p.lex.Peek() == ':' {
		p.lex.Next()
		p.text = "::"
	}
	if p.kind != '"' {
		return
	}
	// Quint strings end at the next quote, even after a backslash or
	// across lines. Go string escapes could hide a subsequent import.
	for {
		switch p.lex.Next() {
		case scanner.EOF:
			p.err = fmt.Errorf("%s: unterminated Quint string", p.lex.Position)
			return
		case '"':
			p.kind = scanner.String
			p.text = string(p.data[p.lex.Offset:p.lex.Pos().Offset])
			return
		}
	}
}

func (p *importParser) take(token string) bool {
	if p.text != token {
		return false
	}
	p.next()
	return true
}

func (p *importParser) name() bool {
	for {
		if p.kind != scanner.Ident {
			return false
		}
		switch p.text {
		case "_", "module", "const", "var", "assume", "val", "pure", "type", "def", "action",
			"run", "temporal", "nondet", "int", "str", "bool", "all", "any", "if", "else",
			"true", "false", "and", "or", "iff", "implies", "leadsTo", "match", "import", "export":
			return false
		}
		p.next()
		if !p.take("::") {
			return true
		}
	}
}

func (p *importParser) head() bool {
	if !p.name() {
		return false
	}
	instance := p.take("(")
	if instance && !p.arguments() {
		return false
	}
	switch {
	case p.take("."):
		return p.take("*") || (!instance && p.name())
	case p.take("as"):
		return p.name()
	default:
		return !instance
	}
}

// Each instance binding has the form name = expr. Leave expression
// semantics to Quint, balancing nested delimiters to locate separators.
func (p *importParser) arguments() bool {
	for {
		if !p.name() || !p.take("=") || p.text == "=" || p.text == ")" || p.text == "," {
			return false
		}
		var stack []string
		for len(stack) != 0 || (p.text != "," && p.text != ")") {
			switch p.text {
			case "", "import":
				return false
			case "(":
				stack = append(stack, ")")
			case "[":
				stack = append(stack, "]")
			case "{":
				stack = append(stack, "}")
			case ")", "]", "}":
				if len(stack) == 0 || stack[len(stack)-1] != p.text {
					return false
				}
				stack = stack[:len(stack)-1]
			}
			p.next()
		}
		p.take(",")
		if p.take(")") {
			return true
		}
	}
}
