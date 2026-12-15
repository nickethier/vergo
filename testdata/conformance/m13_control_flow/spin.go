package flow

// Spin has no loop-carried data. Never execute the true branch natively.
func Spin(again bool) bool {
	for again {
	}
	return true
}
