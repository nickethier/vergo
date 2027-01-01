package service

import (
	"crypto/sha256"
	"fmt"
)

// review pins the two files compiled in isolation for the four service probes.
// A helper, global initializer or rule edit can invalidate a hand-written model.
// Even unrelated edits require re-review before updating these digests. Matching
// the snapshot does not establish a proof of the translation.
func review(impl, rules []byte) error {
	const (
		shop  = "e6657f03fc5bba8cb0c98befc9b23d282b4d0cab9d06188f2ef092818468d762"
		tests = "571bea7dde79ec8768a8ec1581a621c00c35c884fe88999eeddf6d2395439c1b"
	)
	if fmt.Sprintf("%x", sha256.Sum256(impl)) != shop {
		return fmt.Errorf("%w: shop.go changed", ErrUnsupported)
	}
	if fmt.Sprintf("%x", sha256.Sum256(rules)) != tests {
		return fmt.Errorf("%w: shop_test.go changed", ErrUnsupported)
	}
	return nil
}
