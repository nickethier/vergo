// Package selector parses package function names and optional Go type arguments.
package selector

import (
	"go/token"
	"strconv"
	"strings"
)

func ident(s string) bool { return token.IsIdentifier(s) && s != "_" }

// Base removes the type arguments, so Set[string].Has becomes Set.Has.
func Base(s string) string {
	name, rest, ok := strings.Cut(s, "[")
	if i := strings.LastIndex(rest, "]."); ok && i >= 0 {
		return name + rest[i+1:]
	}
	return name
}

// Parse accepts a package function and an optional concrete type list. Keep
// the grammar narrower than types.Eval: no expressions, imports or comments.
func Parse(s string) (string, []string, bool) {
	name, list, found := strings.Cut(s, "[")
	if !found || !ident(name) {
		return name, nil, !found && ident(name)
	}
	args, ok := arguments(list, 0)
	if !ok {
		return "", nil, false
	}
	return name, args, true
}

// list starts just after the opening bracket. A comma inside a named
// instantiation belongs to that type, not the surrounding function.
func arguments(list string, depth int) ([]string, bool) {
	if !strings.HasSuffix(list, "]") || depth > 32 {
		return nil, false
	}
	var args []string
	start, level := 0, 0
	for i, c := range list {
		switch c {
		case '[':
			level++
		case ',', ']':
			if level != 0 {
				if c == ']' {
					level--
				}
				continue
			}
			if c == ']' && i != len(list)-1 {
				return nil, false
			}
			arg := strings.TrimSpace(list[start:i])
			if !typeName(arg, depth+1) {
				return nil, false
			}
			args = append(args, arg)
			start = i + 1
		}
	}
	return args, start == len(list)
}

func typeName(s string, depth int) bool {
	if depth > 32 {
		return false
	}
	name, rest, ok := strings.Cut(s, "[")
	if !ok {
		return ident(s)
	}
	switch name {
	case "", "map":
		n, elem, found := strings.Cut(rest, "]")
		if !found || !typeName(elem, depth+1) {
			return false
		}
		if name == "map" {
			return ident(n)
		}
		if n == "" {
			return true
		}
		length, err := strconv.ParseUint(n, 10, 63)
		return err == nil && strconv.FormatUint(length, 10) == n
	default:
		_, ok := arguments(rest, depth)
		return ident(name) && ok
	}
}
