package core

import (
	"strconv"
	"strings"
)

// Collection identities use canonical Go element names. A negative length
// denotes a dynamic length (slice or string). Zero is a valid, distinct fixed array length.
type collection struct {
	elem   string
	length int
}

func collectionType(t string) (collection, bool) {
	if t == "string" {
		return collection{elem: "uint8", length: -1}, true
	}
	if len(t) < 2 || t[0] != '[' {
		return collection{}, false
	}
	size, elem, ok := strings.Cut(t[1:], "]")
	if !ok {
		return collection{}, false
	}
	if !number(elem) {
		return collection{}, false
	}
	n := -1
	if size != "" {
		v, err := strconv.Atoi(size)
		if err != nil || v < 0 || v > maxIRSize || strconv.Itoa(v) != size {
			return collection{}, false
		}
		n = v
	}
	return collection{elem: elem, length: n}, true
}

func isCollection(t string) bool { _, ok := collectionType(t); return ok }
func isArray(t string) bool      { c, ok := collectionType(t); return ok && c.length >= 0 }
func isSlice(t string) bool      { c, ok := collectionType(t); return ok && t != "string" && c.length < 0 }

// listElem returns the element type of a slice whose elements are not
// numbers, such as []string, []float64 or a slice of structs.
func listElem(t string) (string, bool) {
	elem, ok := strings.CutPrefix(t, "[]")
	return elem, ok && elem != "" && !number(elem)
}

func isList(t string) bool { _, ok := listElem(t); return ok }

// mapType splits the type of a map that is a read-only input, such as
// map[string]int. Its model is a list of entries in which the first one with a
// key counts, so that every Go map has a model.
func mapType(t string) (key, elem string, ok bool) {
	t, ok = strings.CutPrefix(t, "map[")
	if !ok {
		return "", "", false
	}
	return strings.Cut(t, "]")
}

func isMap(t string) bool { _, _, ok := mapType(t); return ok }

// Keep the historical uint64 window ABI unless a new collection occurs.
// Inspect the body too, since a local array need not escape its function.
// Call only after validating the node tree.
func (p *Program) typedCollections() bool {
	typed := func(t string) bool { return t != "[]uint64" && (isCollection(t) || isList(t) || isMap(t)) }
	for _, ts := range [][]string{p.Inputs, p.Results, p.Slots} {
		for _, t := range ts {
			if typed(t) {
				return true
			}
		}
	}
	return visitExpressions(p, func(e *Expr) bool { return typed(e.Type) || buildsSlice(e) })
}
