package nativecontrols

func RuleZero(x uint8) bool         { return x+0 == x }
func RuleSubtractZero(x uint8) bool { return x-0 == x }
func RuleNested(x, y uint8) bool    { return (x+0)-y == x-y }
func RuleBad(x uint8) bool          { return 0-x == x }
