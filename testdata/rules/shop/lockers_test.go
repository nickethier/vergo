package shop

func RuleLockerOneMember(perMember, open, total int, id, member, other, hall string) bool {
	l := NewLockers(LockerLimits{perMember, open, total})
	if l.Assign(id, member, hall) != nil || l.Assign(id, member, hall) != nil {
		return false
	}
	return other == member || l.Assign(id, other, hall) == ErrLockerTaken
}

func RuleLockerCloseTwice(limits LockerLimits, id, member, hall string) bool {
	l := NewLockers(limits)
	if l.Assign(id, member, hall) != nil || l.Open(hall) != 1 {
		return false
	}
	l.Close(id)
	l.Close(id)
	return l.Open(hall) == 0 && l.Hall(id) == hall
}

func RuleLockerFreedByClose(id, member, other, hall string) bool {
	l := NewLockers(LockerLimits{PerHall: 1})
	if id == other || l.Assign(id, member, hall) != nil {
		return true
	}
	l.Close(id)
	return l.Assign(other, member, hall) == nil
}
