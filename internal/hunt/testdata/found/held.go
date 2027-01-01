package found

type shelf struct{ Stock map[string]int }

// HeldMap takes a nil map from a field, which then gets another map.
func HeldMap(s string) bool {
	v := shelf{}
	m := v.Stock
	v.Stock = map[string]int{"k": len(s)}
	return m != nil
}
