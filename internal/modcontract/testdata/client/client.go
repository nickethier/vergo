package client

import "github.com/nickethier/vergo/internal/modcontract/testdata/quota"

func Available(limit, used uint64) uint64 {
	return quota.Remaining(limit, used)
}

func Guarded(limit, used uint64) uint64 {
	if used > limit {
		return 0
	}
	return quota.Left(limit, used)
}
