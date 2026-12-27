package core_test

import (
	"fmt"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

const partsFixture = "../../testdata/conformance/m97_parts"

// Compare compiled functions that lend a field of a struct with fresh and
// restored IR and both Lean definitions, with the struct that each call leaves.
func TestStructParts(t *testing.T) {
	const inputs, decoders = 6, 6 * 3 * 3
	checkObservations(t, partsFixture, "TestNativeParts", "parts", map[string]observed{
		"Deep":           {"text", []string{"word", "word", "int", "int"}, inputs},
		"Local":          {"text", []string{"word", "int"}, inputs},
		"Handed":         {"text", []string{"word", "int"}, inputs},
		"Number":         {"text", []string{"int", "bool", "int"}, inputs},
		"Again":          {"text", []string{"word", "bool"}, inputs},
		"Decoder.Next":   {"decoder", []string{"word", "bool", "decoder"}, decoders},
		"Decoder.Pair":   {"decoder", []string{"int", "decoder"}, decoders},
		"Decoder.Rewind": {"decoder", []string{"decoder"}, decoders},
		"Decoder.Two":    {"decoder", []string{"bool", "decoder"}, decoders},
		"Decoder.Then":   {"decoder", []string{"word", "decoder"}, decoders},
		"Decoder.Mixed":  {"decoder", []string{"int", "decoder"}, decoders},
		"Decoder.Sum":    {"decoder", []string{"word", "decoder"}, decoders},
	}, func(_ string, cells []uint64) (core.Value, string) {
		n := len(cells) - 2
		data, at, count := cells[:n], cells[n:n+1], cells[n+1:]
		in := core.Value{Fields: []core.Value{coreWord("list", data), coreWord("int", at)}}
		return core.Value{Fields: []core.Value{in, coreWord("int", count)}},
			fmt.Sprintf("⟨⟨%s,%s⟩,%s⟩", leanWord("list", data), leanWord("int", at), leanWord("int", count))
	})
}

// Go checks the outer pointer even if the called method ignores its receiver.
func TestStructPartOfNil(t *testing.T) {
	checkPointerValues(t, partsFixture, "TestNativeNil", "nil", map[string]pointerShape{
		"Decoder.Present": {pointerPanics, 2},
		"Decoder.Limit":   {pointerPanics, 2},
	})
}

func TestStructPartUses(t *testing.T) {
	const field, local = "receiver field address escapes or aliases", "unsupported local storage or address use"
	for name, want := range map[string]string{
		"Both.Copy":       field,
		"Both.Same":       field,
		"Decoder.Changed": field,
		"Decoder.Chosen":  field,
		"Decoder.Kept":    field,
		"Decoder.Whole":   field,
		"Element":         "a slice argument, which belongs to the caller",
		"Guarded.Try":     "a method of a lock other than Lock, Unlock",
		"Holder.Next":     local,
		"Text.Add":        field,
		"Unordered":       "Go does not order a field read",
	} {
		if _, err := core.Load(partsFixture, ".", name); err == nil || !strings.Contains(err.Error(), want) {
			t.Errorf("%s: want %q, got %v", name, want, err)
		}
	}
}
