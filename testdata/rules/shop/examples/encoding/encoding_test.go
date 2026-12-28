package encoding

import (
	"unicode/utf8"
)

func EncodedLen(parts []string, limit int) (int, bool) {
	n := 2
	if n > limit {
		return 0, false
	}
	for _, s := range parts {
		if !utf8.ValidString(s) {
			return 0, false
		}
		for _, r := range s {
			sz := utf8.RuneLen(r)
			switch r {
			case '"', '\\', '\n':
				sz = 2
			case '<', '>', '&':
				sz = 6
			}
			if sz > limit-n {
				return 0, false
			}
			n += sz
		}
	}
	return n, true
}
func RuleEncodedLenBounds(parts []string, limit int) bool {
	n, ok := EncodedLen(parts, limit)
	if !ok {
		return n == 0
	}
	return n >= 2 && n <= limit
}
