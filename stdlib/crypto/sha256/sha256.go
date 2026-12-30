// Package sha256 is Go's SHA-256, in a form that Vergo can read. The file
// digest.go is made from Go's own source, which is in the package
// crypto/internal/fips140/sha256. The test in this directory makes it again from
// the installed Go release, and fails if a single character differs. The test also
// has every change, with the reason why the result stays the same.
package sha256

// Sums writes the pieces one after the other to a new hash, and asks for the
// checksum after each of them.
func Sums(pieces []string) []string {
	var sums []string
	d := New()
	for _, p := range pieces {
		d.Write([]byte(p))
		sums = append(sums, string(d.Sum(nil)))
	}
	return sums
}
