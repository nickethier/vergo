package signed

import "example.org/vergo/signed/helper"

type Counts struct {
	Required, Completed, Passed int
}

func matrixPassed(required, completed, passed int) bool {
	return required > 0 && completed == required && passed == required
}

func (c Counts) AllPassed() bool {
	return c.Required > 0 && c.Completed == c.Required && c.Passed == c.Required
}

func MatrixViaHelper(required, completed, passed int) bool {
	return required > 0 && helper.EqualCount(required, completed) && helper.EqualCount(required, passed)
}

func MatrixTuple(required, completed, passed int, flag uint64) (bool, bool) {
	return helper.Effective(required, completed, passed), helper.Set(flag)
}

func Widen(r rune, i int, l int64) (bool, bool, bool) {
	return int64(r) < l, int(r) == i, int64(i) <= l
}

func WidenValues(r rune, i int, j int32) (int64, int, int64, int32) {
	return int64(r), int(j), int64(i), int32(r)
}
