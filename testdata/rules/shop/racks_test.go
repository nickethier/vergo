package shop

func RuleCupRackOneMore(r CupRack, c Cup) bool {
	n := len(r.Cups)
	r.Put(c)
	return len(r.Cups) == n+1
}

func RuleCupRackSlotsEnough(shelves []string) bool { return Slots(shelves) >= len(shelves) }
