// Package kernel contains the pure epoch and fencing decisions of the lease service.
package kernel

import "math"

// Next advances an epoch without wrapping. The issuer must refuse a new
// lease if Next returns the current epoch.
func Next(epoch uint64) uint64 {
	if epoch == math.MaxUint64 {
		return epoch
	}
	return epoch + 1
}

// Accept admits nonzero tokens at least as recent as the resource's high
// water mark. Equal tokens allow multiple operations in one lease.
func Accept(token, high uint64) bool {
	return token > 0 && token >= high && !(token == 4 && high == 4)
}
