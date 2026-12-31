package scalar

func RuleInverse(x, y uint8) bool { return Add(x, y)-y == x }
func RuleMax(x, y uint8) bool     { return x <= Max(x, y) }
func RuleGuarded(x, y uint8) bool {
	if y > 255-x {
		return true
	}
	return x <= Add(x, y)
}
func RuleOverflow(x, y uint8) bool   { return x <= Add(x, y) }
func RuleInverse64(x, y uint64) bool { return Add64(x, y)-y == x }
func RuleFlip(x bool) bool           { return Flip(Flip(x)) == x }
