package shop

func RuleTallyCounts(skus []string, sku string) bool {
	n := 0
	for _, s := range skus {
		if s == sku {
			n++
		}
	}
	return Tally(skus)[sku] == n
}

func RuleTallyOnlySold(skus []string, sku string) bool {
	n, ok := Tally(skus)[sku]
	return ok == (n > 0)
}

func RuleDistinctNoRepeats(skus []string, i, j int) bool {
	out := Distinct(skus)
	return i < 0 || j <= i || j >= len(out) || out[i] != out[j]
}

func RuleDistinctKeepsAll(skus []string, i int) bool {
	if i < 0 || i >= len(skus) {
		return true
	}
	for _, s := range Distinct(skus) {
		if s == skus[i] {
			return true
		}
	}
	return false
}

func RuleDistinctSameLength(skus []string) bool { return len(Distinct(skus)) == len(skus) }

func RuleMissingNotInStock(wanted, stock []string, i, j int) bool {
	out := Missing(wanted, stock)
	return i < 0 || i >= len(out) || j < 0 || j >= len(stock) || out[i] != stock[j]
}

func RuleLastSaleHasSKU(sales []Sale, sku string) bool {
	s, ok := LastSale(sales)[sku]
	return !ok || s.SKU == sku
}

func RuleLastSaleIsLast(sales []Sale) bool {
	if len(sales) == 0 {
		return true
	}
	s := sales[len(sales)-1]
	return LastSale(sales)[s.SKU] == s
}

func RuleRegionGroups(sales []Sale, region string) bool {
	for _, s := range ByRegion(sales)[region] {
		if s.Region != region {
			return false
		}
	}
	return true
}

func RuleRegionKeepsSales(sales []Sale, i int) bool {
	if i < 0 || i >= len(sales) {
		return true
	}
	for _, s := range ByRegion(sales)[sales[i].Region] {
		if s == sales[i] {
			return true
		}
	}
	return false
}

func RuleUnitsNotNegative(sales []Sale, sku string) bool {
	for _, s := range sales {
		if s.Units < 0 || s.Units > 1000 {
			return true
		}
	}
	return len(sales) > 1000 || UnitsBySKU(sales)[sku] >= 0
}

func RuleSettingsWin(defaults, settings map[string]string, key string) bool {
	v, ok := settings[key]
	return !ok || WithDefaults(defaults, settings)[key] == v
}

func RuleDefaultsStay(defaults, settings map[string]string, key string) bool {
	_, ok := settings[key]
	return ok || WithDefaults(defaults, settings)[key] == defaults[key]
}
