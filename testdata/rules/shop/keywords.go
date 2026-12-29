package shop

import (
	"slices"
	"strings"
)

// quoteMarks and spaces cannot be in a keyword.
const (
	quoteMarks = "\"'`“”"
	wordBreaks = " \t\r\n,;/"
)

// CleanKeyword reports whether a word can be a keyword of a product.
func CleanKeyword(word string) bool {
	return word != "" && len(word) <= 24 && !strings.ContainsAny(word, wordBreaks) && !strings.ContainsAny(word, quoteMarks)
}

// AddKeywords adds the clean words to a list. It leaves out words that are there
// already and stops when the list is full.
func AddKeywords(have, words []string, limit int) []string {
	out := slices.Clone(have)
	for _, w := range words {
		if len(out) >= limit {
			break
		}
		if !CleanKeyword(w) || slices.Contains(out, w) {
			continue
		}
		out = append(out, w)
	}
	return out
}

// PageQuery is a request to the search page.
type PageQuery struct {
	Field   string // brand or color, or empty for all
	Text    string
	Exclude bool
}

// ReadQuery reads requests such as brand:acme and -color:red. A field ends at
// the first colon or equals sign. Without a known field, the whole text counts.
func ReadQuery(q string) PageQuery {
	var s PageQuery
	if strings.HasPrefix(q, "-") {
		s.Exclude = true
		q = q[1:]
	}
	end := strings.IndexAny(q, ":=")
	if end <= 0 {
		s.Text = q
		return s
	}
	switch field := q[:end]; field {
	case "brand", "color":
		s.Field = field
		s.Text = q[end+1:]
	default:
		s.Text = q
	}
	return s
}

// FileType returns what follows the last dot of a file name, without the folder.
func FileType(name string) string {
	i := strings.LastIndexAny(name, `./\`)
	if i < 0 || name[i] != '.' {
		return ""
	}
	return name[i+1:]
}
