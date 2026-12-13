package helper

func EqualCount(required, actual int) bool {
	return required == actual
}

func Effective(required, completed, passed int) bool {
	return required > 0 && EqualCount(required, completed) && EqualCount(required, passed)
}

func Set(flag uint64) bool {
	return flag != 0
}
