package shop

// The model finds a heavy item in the bottom layer only if the loop goes on after the top.
func RuleHeavyBottom(p Crate, limit int) bool {
	return len(p.Bottom) == 0 || p.Bottom[0] <= limit || p.Heavy(limit)
}

func RuleHeavyTopOnly(p Crate, limit int) bool {
	return p.Heavy(limit) == Crate{Top: p.Top}.Heavy(limit)
}

func RuleFirstCodeNotEmpty(label []string) bool {
	i := FirstCode(label)
	return i < 0 || i < len(label) && label[i] != ""
}

func RuleFirstCodeIsFirst(label []string, at int) bool {
	i := FirstCode(label)
	return at < 0 || at >= len(label) || label[at] == "" || i >= 0 && i <= at
}

func RuleCodesAtMostAll(label []string) bool { return CountCodes(label) <= len(label) }

func RuleCodesAll(label []string) bool { return CountCodes(label) == len(label) }

func RulePostageOfTwo(grams, cents int) bool {
	if grams < 0 || grams > 30000 || cents < 1 || cents > 1000 {
		return true
	}
	return Postage(grams, flat(80), Fee{}, byWeight(cents)) >= 80
}

func RulePostageByWeight(cents int) bool { return Postage(100, byWeight(cents)) == cents }

func RuleRetriesTwice(limit int) bool {
	again := Retries(limit)
	first, second := again(), again()
	return !second || first && limit >= 2
}

func RuleRetriesEnd(limit int) bool {
	again := Retries(limit)
	return limit > 2 || !(again() && again() && again())
}

func RuleLabelsKeepNote(from, to, note string) bool {
	return CrateLabels(from, to, note)["crate.note"] == note
}

func RuleDepotsNamed(names []string) bool {
	for name, n := range Depots(names) {
		if name == "" || n < 1 {
			return false
		}
	}
	return true
}

func RuleDepotsBusy(names []string) bool {
	for _, n := range Depots(names) {
		if n > 3 {
			return false
		}
	}
	return true
}

func RuleStopFitsRoute(route, stop string) bool {
	return !HasStop(route, stop) || len(stop) <= len(route)
}

func RuleLabelsOnlySender(from string) bool {
	for key := range CrateLabels(from, "", "") {
		if key != "crate.from" {
			return false
		}
	}
	return true
}

func RuleScalesEmpty(s Scales) bool {
	return len(s.Front) > 0 || len(s.Back) > 0 || s.Total() == 0
}
