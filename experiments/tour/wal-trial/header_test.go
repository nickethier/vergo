package waltrial

func RuleHeaderRoundTrip(length uint32, kind byte) bool {
	got, ok := DecodeHeader(EncodeHeader(length, kind))
	return ok && got.Length == length && got.Kind == kind
}

func RuleHeaderCutOff(b []byte) bool {
	_, ok := DecodeHeader(b)
	return ok == (len(b) >= HeaderSize)
}

func RuleHeaderFields(b []byte) bool {
	h, ok := DecodeHeader(b)
	if !ok {
		return true
	}
	return h.Kind == b[4]
}
