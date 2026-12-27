package main

import (
	"fmt"
	"os"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

// A call of math.Round has a definition of its own in a model. This proves that
// the source of the selected Go release returns the same for every argument, with
// an int of 64 and of 32 bits.
func TestRoundSource(t *testing.T) {
	requireLeanForVerify(t)
	var source strings.Builder
	source.WriteString(core.FloatDefinitions())
	for _, target := range []struct{ arch, name string }{{"amd64", "Source64"}, {"386", "Source32"}} {
		t.Setenv("GOARCH", target.arch)
		p, err := core.Load("../..", "math", "Round")
		if err != nil {
			t.Fatal(err)
		}
		text, err := core.Render(p, "auto")
		if err != nil {
			t.Fatal(err)
		}
		text = certificate.ReplaceAllString(text, "")
		i := strings.Index(text, "\nset_option linter.unusedVariables false in\ndef implementation ")
		if i < 0 {
			t.Fatalf("no model of math.Round:\n%s", text)
		}
		fmt.Fprintf(&source, "\nnamespace %s\n%s\nend %[1]s\n", target.name, text[i:])
	}
	proof, err := os.ReadFile("../../stdlib/math/round.lean")
	if err != nil {
		t.Fatal(err)
	}
	// Run also checks that the proofs use nothing but Lean's standard axioms.
	_, out, err := check.Run(source.String() + string(proof) + "\ntheorem checked : (∀ x, Source64.implementation x = Vergo.Float64.round x) ∧ ∀ x, Source32.implementation x = Vergo.Float64.round x := RoundSource.proved\n#print axioms checked\n")
	if err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
