package callers

import "github.com/nickethier/vergo/internal/modcontract/testdata/quota"

func After(limit, used uint64) uint64 {
	_ = quota.Remaining(limit, used)
	panic("later")
}

func Split(left bool, limit, used uint64) uint64 {
	if left {
		return quota.Remaining(limit, used)
	}
	return quota.Remaining(limit, used)
}
