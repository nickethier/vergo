package traceval

import (
	"fmt"
	"reflect"
	"slices"
	"sort"
	"strings"
	"unicode"
)

// Event renders a Quint sum-type constructor application. One argument becomes
// the payload; several become a tuple payload; none yields a bare constructor.
func Event(name string, args ...any) string {
	switch len(args) {
	case 0:
		return name
	case 1:
		return name + "(" + Q(args[0]) + ")"
	}
	parts := make([]string, len(args))
	for i, a := range args {
		parts[i] = Q(a)
	}
	return name + "((" + strings.Join(parts, ", ") + "))"
}

// Q renders a Go value as a Quint expression.
//
//	string, bool, ints  -> literal
//	map[string]bool     -> Set of keys mapped to true
//	other maps          -> Map(k -> v, ...) in key order
//	slices              -> list literal
//	structs             -> record, field names with a lowercase first letter
func Q(v any) string {
	return quint(reflect.ValueOf(v))
}

func quint(v reflect.Value) string {
	switch v.Kind() {
	case reflect.String:
		return fmt.Sprintf("%q", v.String())
	case reflect.Bool:
		return fmt.Sprint(v.Bool())
	case reflect.Int, reflect.Int8, reflect.Int16, reflect.Int32, reflect.Int64:
		if v.Int() < 0 {
			return fmt.Sprintf("(%d)", v.Int())
		}
		return fmt.Sprint(v.Int())
	case reflect.Uint, reflect.Uint8, reflect.Uint16, reflect.Uint32, reflect.Uint64:
		return fmt.Sprint(v.Uint())
	case reflect.Pointer, reflect.Interface:
		return quint(v.Elem())
	case reflect.Slice, reflect.Array:
		parts := make([]string, v.Len())
		for i := range parts {
			parts[i] = quint(v.Index(i))
		}
		return "[" + strings.Join(parts, ", ") + "]"
	case reflect.Map:
		keys := v.MapKeys()
		sort.Slice(keys, func(i, j int) bool { return fmt.Sprint(keys[i]) < fmt.Sprint(keys[j]) })
		if v.Type().Elem().Kind() == reflect.Bool {
			var members []string
			for _, k := range keys {
				if v.MapIndex(k).Bool() {
					members = append(members, quint(k))
				}
			}
			return "Set(" + strings.Join(members, ", ") + ")"
		}
		entries := make([]string, len(keys))
		for i, k := range keys {
			entries[i] = quint(k) + " -> " + quint(v.MapIndex(k))
		}
		return "Map(" + strings.Join(entries, ", ") + ")"
	case reflect.Struct:
		var fields []string
		for i := range v.NumField() {
			f := v.Type().Field(i)
			if !f.IsExported() {
				continue
			}
			name := []rune(f.Name)
			name[0] = unicode.ToLower(name[0])
			fields = append(fields, string(name)+": "+quint(v.Field(i)))
		}
		return "{ " + strings.Join(fields, ", ") + " }"
	}
	panic(fmt.Sprintf("traceval: cannot render %s as Quint", v.Kind()))
}

func sortOps(ops []op) {
	slices.SortFunc(ops, func(a, b op) int {
		switch {
		case a.inv != b.inv:
			return int(a.inv - b.inv)
		default:
			return int(a.ret - b.ret)
		}
	})
}
