package paths

import "path/filepath"

// Here reads the working directory.
func Here(p string) (string, error) { return filepath.Abs(p) }

// Links reads the file system.
func Links(p string) (string, error) { return filepath.EvalSymlinks(p) }

// buffer is a copy of the type in package path. Vergo knows only the original.
type buffer struct {
	s   string
	buf []byte
	w   int
}

func (b *buffer) append(c byte) {
	if b.buf == nil {
		if b.w < len(b.s) && b.s[b.w] == c {
			b.w++
			return
		}
		b.buf = make([]byte, len(b.s))
		copy(b.buf, b.s[:b.w])
	}
	b.buf[b.w] = c
	b.w++
}

// Copied uses the copy.
func Copied(s string) int {
	b := buffer{s: s}
	b.append('/')
	return b.w
}
