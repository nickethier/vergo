package core

import (
	"go/scanner"
	"go/token"
	"go/types"
	"strings"
)

// The models can keep a struct with an error from one pass of a loop to the
// next only if each field is a variable of its own. So in a function with a
// loop, the new code has
//
//	d_err, d_n = t.err, t.n
//
// for d = t, and decoder{err: d_err, n: d_n} where it uses all of d.

// split rewrites the variables of such structs in the body of a function.
func (u *handedUnit) split(body string) string {
	if !strings.Contains(body, "\nfor ") && !strings.HasPrefix(body, "for ") {
		return body
	}
	for _, s := range u.variables {
		if s.form.kind == structForm || s.form.kind == stateForm || s.form.kind == plainForm {
			body = u.splitOne(body, s.first, s.form.pointeeOrSelf(), s.param >= 0)
		}
	}
	return body
}

func (f form) pointeeOrSelf() form {
	if f.kind == stateForm {
		return f.pointee()
	}
	return f
}

func (u *handedUnit) splitOne(body, name string, f form, param bool) string {
	s := structOf(f.t)
	if s == nil || f.kind != plainForm && f.kind != structForm || !keepsError(f, map[types.Type]bool{}) {
		return body
	}
	var fields []string
	var forms []form
	for i := range s.NumFields() {
		if s.Field(i).Name() == "_" {
			return body
		}
		if field := f.field(i); field.kind != knownForm {
			fields = append(fields, s.Field(i).Name())
			forms = append(forms, field)
		}
	}
	list := func(prefix, sep string) string {
		parts := make([]string, len(fields))
		for i, field := range fields {
			parts[i] = prefix + sep + field
		}
		return strings.Join(parts, ", ")
	}
	parts := make([]string, len(fields))
	for i, field := range fields {
		parts[i] = field + ": " + name + "_" + field
	}
	whole := "(" + u.h.text(f) + "{" + strings.Join(parts, ", ") + "})"
	var out strings.Builder
	if param {
		out.WriteString(list(name, "_") + " := " + list(name, ".") + "\n")
	}
	for line := range strings.SplitAfterSeq(body, "\n") {
		rest, assigned := strings.CutPrefix(line, name+" = ")
		declared := strings.HasPrefix(line, "var "+name+" ")
		op := " = "
		if declared {
			_, rest, assigned = strings.Cut(line, " = ")
			op = " := "
			if !assigned {
				// The value follows after a test, see guard.
				for i, field := range fields {
					out.WriteString("var " + name + "_" + field + " " + u.h.text(forms[i]) + "\n")
				}
				continue
			}
		}
		if !assigned {
			out.WriteString(replaceName(line, name, whole))
			continue
		}
		t := u.h.name("t")
		out.WriteString(t + " := " + replaceName(rest, name, whole))
		out.WriteString(list(name, "_") + op + list(t, ".") + "\n")
	}
	text := out.String()
	for i, field := range fields {
		text = u.splitOne(text, name+"_"+field, forms[i], false)
	}
	return text
}

// replaceName writes d_f for d.f, and whole for d.
func replaceName(line, name, whole string) string {
	if !strings.Contains(line, name) {
		return line
	}
	var s scanner.Scanner
	fset := token.NewFileSet()
	file := fset.AddFile("", fset.Base(), len(line))
	s.Init(file, []byte(line), nil, 0)
	var out strings.Builder
	done := 0
	selected := false // The name before is a value whose field this is.
	for {
		pos, tok, lit := s.Scan()
		if tok == token.EOF {
			break
		}
		at := file.Offset(pos)
		if tok == token.IDENT && lit == name && !selected {
			out.WriteString(line[done:at])
			done = at + len(name)
			if done < len(line) && line[done] == '.' && !strings.HasPrefix(line[done:], "...") {
				out.WriteString(name + "_")
				done++
			} else {
				out.WriteString(whole)
			}
		}
		selected = tok == token.PERIOD
	}
	out.WriteString(line[done:])
	return out.String()
}

// keepsError reports whether a field of the struct f is an error.
func keepsError(f form, seen map[types.Type]bool) bool {
	s := structOf(f.t)
	if s == nil || f.kind != plainForm && f.kind != structForm || seen[f.t] {
		return false
	}
	seen[f.t] = true
	for i := range s.NumFields() {
		if isError(s.Field(i).Type()) || keepsError(f.field(i), seen) {
			return true
		}
	}
	return false
}
