package mutants

import "github.com/nickethier/vergo/internal/modcontract/testdata/quota"

// Both calls violate the precondition on (0, 1). The guard in Reversed
// comes too late and discarding a return value cannot erase a call.
func Reversed(limit, used uint64) bool {
	return quota.Remaining(limit, used) > 0 && used <= limit
}

func Discard(limit, used uint64) uint64 {
	_ = quota.Remaining(limit, used)
	return limit
}

// Swapped reaches an invalid call on (1, 0) despite the guard.
func Swapped(limit, used uint64) uint64 {
	if used > limit {
		return 0
	}
	return quota.Remaining(used, limit)
}
