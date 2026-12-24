// Package remote keeps a map to itself.
package remote

var texts = map[int]string{200: "OK", 404: "Not Found", -1: "?"}

func Text(code int) string { return texts[code] }
