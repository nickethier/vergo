package core

import (
	"os"
	"path/filepath"
	"testing"
)

// Code of the checked packages that changes a list of tables is found too.
func TestChangedCharacterTables(t *testing.T) {
	for code, want := range map[string]bool{
		"": true,
		"func G() { unicode.PrintRanges = unicode.PrintRanges[:1] }": false,
	} {
		dir := t.TempDir()
		source := "package text\n\nimport \"unicode\"\n\nfunc F(r rune) bool { return unicode.In(r, unicode.PrintRanges...) }\n\n" + code + "\n"
		for name, text := range map[string]string{"go.mod": "module text\n\ngo 1.26\n", "text.go": source} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		if _, err := Load(dir, ".", "F"); (err == nil) != want {
			t.Errorf("%q: got %v", code, err)
		}
	}
}
