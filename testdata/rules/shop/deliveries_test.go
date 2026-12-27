package shop

func RuleGateInRange(text string) bool {
	_, gate, err := ParseGate(text)
	return err != nil || gate >= 1 && gate <= 400
}

func RuleGateHasDepot(text string) bool {
	depot, _, err := ParseGate(text)
	return err != nil || depot != ""
}

func RuleWindowInOrder(text string) bool {
	from, to, err := ParseWindow(text)
	return err != nil || from <= to
}

func RulePickupGateExists(text string) bool {
	gate := PickupGate(text)
	return gate >= 1 && gate <= 400
}
