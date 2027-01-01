package quota

func Remaining(limit, used uint64) uint64 {
	return limit - used
}

func CanAllocate(limit, used, requested uint64) bool {
	if used > limit {
		return false
	}
	return requested <= Remaining(limit, used)
}

func Allocate(limit, used, requested uint64) uint64 {
	if used > limit {
		return 0
	}
	remaining := Remaining(limit, used)
	if requested > remaining {
		return 0
	}
	return Remaining(limit, used+requested)
}

func Left(limit, used uint64) uint64 {
	return Remaining(limit, used)
}
