package shop

import "slices"

func RuleDutyKnown(d Duty, action string) bool {
	return !MayDo(d, action) || d == "clerk" || d == "manager"
}

func RuleOnlyManagerRefunds(d Duty) bool { return MayDo(d, "refund") == (d == "manager") }

func RuleClerkCloses(d Duty, action string) bool {
	return !MayDo(d, action) || d == "manager" || action == "close"
}

func RuleAdvanceOneStage(c Consignment, to Shipment) bool {
	before := c
	if !c.Advance(to) {
		return c == before
	}
	return c.Stage == to && (before.Stage == Packed && to == Sent || before.Stage == Sent && to == Delivered)
}

func RuleDeliveredStays(moves int, to Shipment) bool {
	c := Consignment{Stage: Delivered, Moves: moves}
	return !c.Advance(to) && c.Moves == moves
}

func RuleTariffPositive(from, to string) bool {
	cost, ok := Tariff(from, to)
	return ok == (cost > 0)
}

func RuleTariffNeedsTwoPlaces(place string) bool {
	_, ok := Tariff(place, place)
	return !ok
}

func RuleExtraSeatsLarge(name, extra string) bool {
	return ExtraSeats(name, extra) == 0 || name == "large"
}

func RulePreferencesKeepUser(user map[string]string, name string) bool {
	value, ok := user[name]
	return !ok || Preferences(user)[name] == value
}

func RulePreferencesHaveTheme(user map[string]string) bool {
	_, ok := Preferences(user)["theme"]
	return ok
}

func RulePreferencesKeepDefault(user map[string]string) bool {
	_, ok := user["lang"]
	return ok || Preferences(user)["lang"] == "en"
}

func RuleOverride(a, b map[string]string, name string) bool {
	if value, ok := b[name]; ok {
		return Override(a, b)[name] == value
	}
	return Override(a, b)[name] == a[name]
}

func RuleSettingRemoved(settings map[string]string, name, other string) bool {
	out := WithoutSetting(settings, name)
	_, ok := out[name]
	return !ok && (other == name || out[other] == settings[other])
}

func RuleStockNamesOrdered(stock map[string]int, i, j int) bool {
	names := StockNames(stock)
	return i < 0 || j <= i || j >= len(names) || names[i] < names[j]
}

func RuleStockNamesComplete(stock map[string]int, name string) bool {
	_, ok := stock[name]
	return slices.Contains(StockNames(stock), name) == ok
}

func RuleStockNamesKnown(stock map[string]int, i int) bool {
	names := StockNames(stock)
	if i < 0 || i >= len(names) {
		return true
	}
	_, ok := stock[names[i]]
	return ok
}

func RuleSheetSize(xs []string, number, size int) bool {
	return len(Sheet(xs, number, size)) <= max(size, 0)
}

func RuleSheetStart(xs []string, number, size int) bool {
	out := Sheet(xs, number, size)
	return len(out) == 0 || out[0] == xs[(number-1)*size]
}
