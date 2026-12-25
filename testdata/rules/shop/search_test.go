package shop

import "unicode/utf8"

func RuleCheckNote(note string) bool {
	return (CheckNote(note) == nil) == (utf8.ValidString(note) && len(note) <= maxNote)
}
func RuleFoundOptionHasName(options []Option, name string) bool {
	o, ok := FindOption(options, name)
	return !ok || o.Name == name
}
func RuleReceiptLineFits(name string, width int) bool {
	line, _ := ReceiptLine(name, width)
	return width <= 0 || len(line) <= width
}
func RuleReceiptLineKeepsText(name string, width int) bool {
	line, rest := ReceiptLine(name, width)
	return line+rest == name
}
