package shop

func RuleShelfReadsBack(shelf uint16, buf []byte, off int) bool {
	if off < 0 || off > len(buf) {
		return true
	}
	end, err := PutShelf(shelf, buf, off)
	if err != nil {
		return off+2 > len(buf)
	}
	got, next, err := ReadShelf(buf, off)
	return err == nil && got == shelf && next == end
}

func RuleBarcodeReadsBack(code uint32, buf []byte, off int) bool {
	if off < 0 || off > len(buf) || code >= 1<<24 {
		return true
	}
	if _, err := PutBarcode(code, buf, off); err != nil {
		return off+3 > len(buf)
	}
	got, _, err := ReadBarcode(buf, off)
	return err == nil && got == code
}

func RuleBarcodeKeepsRest(code uint32, buf []byte, off, other int) bool {
	if off < 0 || off > len(buf) || other < 0 || other >= len(buf) {
		return true
	}
	old := buf[other]
	PutBarcode(code, buf, off)
	return other >= off && other < off+3 || buf[other] == old
}

func RuleTagKeepsShelf(shelf uint16, code uint32, buf []byte, off int) bool {
	if off < 0 || off > len(buf) {
		return true
	}
	if _, err := PutTag(shelf, code, buf, off); err != nil {
		return true
	}
	got, _, err := ReadShelf(buf, off)
	return err == nil && got == shelf
}

func RuleAnyBarcodeReadsBack(code uint32, buf []byte, off int) bool {
	if off < 0 || off > len(buf) {
		return true
	}
	if _, err := PutBarcode(code, buf, off); err != nil {
		return true
	}
	got, _, err := ReadBarcode(buf, off)
	return err == nil && got == code
}
