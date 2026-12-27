package shop

func RuleJoinLonger(w *Waiting, name string, units int) bool {
	return w.Join(name, units).Len() == w.Len()+1
}

func RuleJoinWaits(w *Waiting, name string, units int) bool { return w.Join(name, units).Has(name) }

func RuleLeaveGone(w *Waiting, name string) bool { return !w.Leave(name).Has(name) }

// This is wrong for a customer who waits twice.
func RuleLeaveOne(w *Waiting, name string) bool { return w.Leave(name).Len() >= w.Len()-1 }

func RuleLeaveOthers(w *Waiting, name, other string) bool {
	return name == other || w.Leave(name).Has(other) == w.Has(other)
}

func RulePutHolds(s *Aisle, code int) bool { return s.Put(code).Holds(code) }

func RulePutCount(s *Aisle, code int) bool {
	before, after := s.Count(), s.Put(code).Count()
	return after == before || after == before+1
}

func RuleLevelsAtMostCount(s *Aisle) bool { return s.Levels() <= s.Count() }

func RuleOrdersPositive(n int) bool { return n < 0 || n > 20 || Orders(n) >= 1 }

func RuleBoxSizePositive(a, b int) bool { return a <= 0 || b < 0 || BoxSize(a, b) >= 1 }
