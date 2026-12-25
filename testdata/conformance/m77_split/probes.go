// Package split cuts strings at a separator.
package split

import "strings"

// Parts returns the number of fields in a record.
func Parts(record string) int { return len(strings.Split(record, ":")) }

// Name returns the first field.
func Name(record string) string { return strings.Split(record, ":")[0] }

// Setting cuts a line at its first equals sign.
func Setting(line string) (key, value string, ok bool) {
	parts := strings.SplitN(line, "=", 2)
	if len(parts) != 2 {
		return "", "", false
	}
	return parts[0], parts[1], true
}

// Has reports whether name is one of the tags.
func Has(tags, name string) bool {
	for _, tag := range strings.Split(tags, ",") {
		if tag == name {
			return true
		}
	}
	return false
}

func extend(xs []int, n int) []int {
	for i := range n {
		xs = append(xs, i)
	}
	return xs
}
