package shop

import (
	"errors"
	"io"
)

// What the search in the catalog needs: words, a hash and the count in an index file.

var fillers = map[string]bool{"the": true, "a": true, "for": true}

// QueryWords splits a query at spaces and leaves out words that are in every text.
func QueryWords(query string) []string {
	var words []string
	start := -1
	for i := 0; i < len(query); i++ {
		if query[i] == ' ' {
			if start >= 0 {
				if word := query[start:i]; !fillers[word] {
					words = append(words, word)
				}
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		if word := query[start:]; !fillers[word] {
			words = append(words, word)
		}
	}
	return words
}

// IndexFields splits a line at commas and leaves out empty fields.
func IndexFields(line string) []string {
	var fields []string
	start := -1
	for i := 0; i < len(line); i++ {
		if line[i] == ',' {
			if start >= 0 {
				fields = append(fields, line[start:i])
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		fields = append(fields, line[start:])
	}
	return fields
}

// ShelfSlot spreads article numbers over the index.
func ShelfSlot(article int32) int32 {
	k := uint32(article)
	k += ^(k << 9)
	k ^= k >> 14
	k += k << 4
	k ^= k >> 10
	k *= 9
	return int32(k)
}

var errLongCount = errors.New("count too long")

// ReadCount reads a count in groups of seven bits. The byte 0x80 at the start
// stands for a count that nobody made yet.
func ReadCount(r io.ByteReader) (count uint32, missing bool, err error) {
	for i := 0; i < 5; i++ {
		b, err := r.ReadByte()
		if err != nil {
			return 0, false, err
		}
		if i == 0 && b == 0x80 {
			return 0, true, nil
		}
		count |= uint32(b&0x7f) << (7 * i)
		if b < 0x80 {
			return count, false, nil
		}
	}
	return 0, false, errLongCount
}
