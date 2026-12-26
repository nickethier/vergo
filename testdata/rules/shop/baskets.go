package shop

// Code that fills maps: counts, sets, indexes and groups.

type Sale struct {
	SKU    string
	Region string
	Units  int
}

// Tally counts how often each SKU was sold.
func Tally(skus []string) map[string]int {
	counts := map[string]int{}
	for _, sku := range skus {
		counts[sku]++
	}
	return counts
}

// Distinct removes repeated SKUs and keeps the order of the first ones.
func Distinct(skus []string) []string {
	seen := make(map[string]struct{}, len(skus))
	var out []string
	for _, sku := range skus {
		if _, ok := seen[sku]; ok {
			continue
		}
		seen[sku] = struct{}{}
		out = append(out, sku)
	}
	return out
}

// Missing returns the wanted SKUs that are not in stock.
func Missing(wanted, stock []string) []string {
	have := map[string]bool{}
	for _, sku := range stock {
		have[sku] = true
	}
	var out []string
	for _, sku := range wanted {
		if !have[sku] {
			out = append(out, sku)
		}
	}
	return out
}

// LastSale finds the latest sale of each SKU.
func LastSale(sales []Sale) map[string]Sale {
	last := make(map[string]Sale, len(sales))
	for _, s := range sales {
		last[s.SKU] = s
	}
	return last
}

// ByRegion groups sales.
func ByRegion(sales []Sale) map[string][]Sale {
	groups := map[string][]Sale{}
	for _, s := range sales {
		groups[s.Region] = append(groups[s.Region], s)
	}
	return groups
}

// UnitsBySKU adds up the units of each SKU.
func UnitsBySKU(sales []Sale) map[string]int {
	units := map[string]int{}
	for _, s := range sales {
		units[s.SKU] += s.Units
	}
	return units
}

// WithDefaults lets settings replace the defaults.
func WithDefaults(defaults, settings map[string]string) map[string]string {
	out := make(map[string]string, len(defaults))
	for k, v := range defaults {
		out[k] = v
	}
	for k, v := range settings {
		out[k] = v
	}
	return out
}
