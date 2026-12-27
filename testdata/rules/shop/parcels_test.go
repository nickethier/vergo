package shop

import "errors"

func RuleLabelRoundTrip(l Label) bool {
	got, err := ScanLabel(PrintLabel(l))
	return err == nil && got == l
}

func RuleLabelNeedsFourBytes(data []byte) bool {
	_, err := ScanLabel(data)
	return (err == nil) == (len(data) >= 4)
}

func RuleLabelCutOff(data []byte) bool {
	_, err := ScanLabel(data)
	return len(data) >= 4 || errors.Is(err, ErrCutOff)
}

// This is wrong: any byte other than 0 means fragile.
func RuleLabelSameBytes(data []byte) bool {
	l, err := ScanLabel(data)
	return err != nil || len(data) != 4 || PrintLabel(l)[1] == data[1]
}

func RuleServiceFirst(data []byte) bool { return len(data) == 0 || ServiceOf(data) == data[0] }

func RuleSmallWeight(b byte) bool {
	n, err := ParcelWeight([]byte{b})
	return b >= 128 || err == nil && n == uint64(b)
}

func RuleNoteText(kind, a, b byte) bool {
	k, text, err := SplitNote([]byte{kind, a, b})
	return err == nil && k == kind && len(text) == 2 && text[0] == a && text[1] == b
}

func RuleNoteLength(data []byte) bool {
	_, text, err := SplitNote(data)
	return err != nil || len(text) == len(data)-1
}

func RuleFieldByteKeeps(b byte) bool {
	got, err := FieldByte(b)
	return err == nil && got == b
}

func RuleFieldByteRejects(n int) bool {
	_, err := FieldByte(n)
	return err != nil
}

func RuleCheckLabelAgrees(data []byte) bool {
	return errors.Is(CheckLabel(data), ErrCutOff) == (len(data) < 4)
}
