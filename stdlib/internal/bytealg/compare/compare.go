// Copyright 2018 The Go Authors. All rights reserved.
// Go's license is at https://go.dev/LICENSE.

// Made from Go's strings/compare.go and internal/bytealg/compare_generic.go by compare_test.go. Do not edit.

// Package compare is the plain Go version of strings.Compare.
package compare

func Compare(a, b string) int {
	return CompareString(a, b)
}

func CompareString(a, b string) int {
	return runtime_cmpstring(a, b)
}

func runtime_cmpstring(a, b string) int {
	l := len(a)
	if len(b) < l {
		l = len(b)
	}
	for i := 0; i < l; i++ {
		c1, c2 := a[i], b[i]
		if c1 < c2 {
			return -1
		}
		if c1 > c2 {
			return +1
		}
	}
	if len(a) < len(b) {
		return -1
	}
	if len(a) > len(b) {
		return +1
	}
	return 0
}
