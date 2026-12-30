package handed

import (
	"crypto/sha256"
	"encoding/base64"
)

func Base64Std(b []byte) string    { return base64.StdEncoding.EncodeToString(b) }
func Base64URL(b []byte) string    { return base64.URLEncoding.EncodeToString(b) }
func Base64RawStd(b []byte) string { return base64.RawStdEncoding.EncodeToString(b) }
func Base64RawURL(b []byte) string { return base64.RawURLEncoding.EncodeToString(b) }
func Base64Text(s string) string   { return "id=" + (base64.URLEncoding).EncodeToString([]byte(s)) }
func Base64Hash(s string) string {
	h := sha256.Sum256([]byte(s))
	return base64.RawURLEncoding.EncodeToString(h[:])
}
func Base64Parts(x [7]byte, n int) string {
	if n&1 == 0 {
		return base64.StdEncoding.EncodeToString(x[:n&7])
	}
	return base64.RawStdEncoding.EncodeToString(x[2:]) + base64.StdEncoding.EncodeToString(x[1:3])
}
func Base64Late(x [5]byte) string {
	a := base64.StdEncoding.EncodeToString(x[:])
	x[1] ^= 0xf7
	return a + base64.RawURLEncoding.EncodeToString(x[:])
}
func Base64Sum(b []byte) string {
	h := sha256.New()
	h.Write(b)
	return base64.StdEncoding.EncodeToString(h.Sum([]byte("v1")))
}
