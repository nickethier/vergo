package mapresult

func Choose(m map[bool]uint64, alias bool) map[bool]uint64 {
	if alias {
		return m
	}
	if m == nil {
		return nil
	}
	out := make(map[bool]uint64)
	if x, ok := m[false]; ok {
		out[false] = x
	}
	if x, ok := m[true]; ok {
		out[true] = x
	}
	return out
}
func Copy(m map[bool]*uint64) map[bool]*uint64 {
	if m == nil {
		return nil
	}
	out := make(map[bool]*uint64)
	if x, ok := m[false]; ok {
		out[false] = x
	}
	if x, ok := m[true]; ok {
		out[true] = x
	}
	return out
}

func Remove(a, b map[bool]uint64) map[bool]uint64 {
	delete(b, true)
	return b
}
