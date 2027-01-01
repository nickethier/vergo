package native

import (
	"bytes"
	"context"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/certificate"
	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
)

const scalar = "../proofbench/testdata/scalar"

func request(id string, o *logic.Obligation) engine.Request {
	return engine.Request{ID: id, Goal: o, Budget: time.Second, Allowed: engine.Native, Policy: engine.RequireBoth}
}

func exercise(t *testing.T, r engine.Request, want engine.Status) engine.Attempt {
	t.Helper()
	a, err := engine.Execute(t.Context(), r, engine.Native, Runner{})
	if err != nil || a.Status != want {
		t.Fatalf("%s: %+v, %v", r.ID, a, err)
	}
	if want == engine.Candidate {
		b := a.Artifact.Bytes
		checked, err := certificate.Check(t.Context(), r.Goal, b)
		if a.Artifact.Format != Format || err != nil || checked.ObligationID != r.Goal.ID() || checked.ArtifactDigest != sha256.Sum256(b) {
			t.Fatalf("independent check: %+v %v", checked, err)
		}
		r.ID += "-repeat"
		again, err := engine.Execute(t.Context(), r, engine.Native, Runner{})
		if err != nil || again.Status != want || !bytes.Equal(b, again.Artifact.Bytes) {
			t.Fatal("nondeterministic certificate")
		}
	}
	return a
}

func TestCorpus(t *testing.T) {
	p, err := condition.Generate(scalar, nil, nil, ".")
	if err != nil {
		t.Fatal(err)
	}
	if err := p.Validate(scalar, nil, nil, "."); err != nil {
		t.Fatal(err)
	}
	expected := map[string]engine.Status{"RuleInverse": engine.Candidate, "RuleInverse64": engine.Candidate, "RuleFlip": engine.Candidate, "RuleGuarded": engine.Unsupported, "RuleMax": engine.Unsupported, "RuleOverflow": engine.Witness}
	for _, root := range p.Roots() {
		id := root.Origin.Program
		name := id[strings.LastIndexByte(id, '.')+1:]
		a := exercise(t, request(id, root.Claim), expected[name])
		delete(expected, name)
		if name == "RuleInverse" && root.Claim.Spec().Width == 64 {
			if fmt.Sprintf("%x", sha256.Sum256(a.Artifact.Bytes)) != "61635ae0c8fe7f09a2cde4526750b90c5366650ced92c8fd104758f82c8ff696" {
				t.Fatal("wrong v1 certificate")
			}
		}
		if name == "RuleOverflow" {
			if len(root.Claim.Spec().Assumptions) != 0 || len(root.Claim.Spec().Dependencies) != 0 {
				t.Fatal("Go replay requires an unconditional rule")
			}
			replay(t, a.Witness.Inputs)
		}
	}
	if len(expected) != 0 {
		t.Fatal(expected)
	}
}

// Overlay an additional test on the original Go package. The compiler
// sees the unchanged rule and its helpers, including the _test.go file.
func replay(t *testing.T, xs []uint64) {
	t.Helper()
	dir := t.TempDir()
	src := filepath.Join(dir, "replay_test.go")
	target, err := filepath.Abs(filepath.Join(scalar, "native_replay_test.go"))
	if err != nil {
		t.Fatal(err)
	}
	code := fmt.Sprintf(`package scalar
import "testing"
func TestNativeReplay(t *testing.T) {
 if RuleOverflow(%d,%d){t.Fatal("witness did not reproduce")}
}
`, xs[0], xs[1])
	if err := os.WriteFile(src, []byte(code), 0600); err != nil {
		t.Fatal(err)
	}
	overlay := filepath.Join(dir, "overlay.json")
	data, err := json.Marshal(map[string]map[string]string{"Replace": {target: src}})
	if err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(overlay, data, 0600); err != nil {
		t.Fatal(err)
	}
	cmd := exec.CommandContext(t.Context(), "go", "test", "-overlay", overlay, "-count=1", "-v", "-run", "^TestNativeReplay$", ".")
	cmd.Dir = scalar
	if out, err := cmd.CombinedOutput(); err != nil || !bytes.Contains(out, []byte("--- PASS: TestNativeReplay ")) {
		t.Fatalf("%v: %s", err, out)
	}
}

func goal(t testing.TB, s logic.Spec) *logic.Obligation {
	t.Helper()
	o, err := logic.New(s)
	if err != nil {
		t.Fatal(err)
	}
	return o
}

func TestBothSides(t *testing.T) {
	// cancel(cancel(x,y),y) == cancel(x,z)
	s := logic.Spec{Width: 32, Inputs: []logic.Sort{logic.BV64, logic.BV64, logic.BV64}}
	for i := range s.Inputs {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Arg, Sort: logic.BV64, Value: uint64(i)})
	}
	cancel := func(x, y uint32) uint32 {
		i := uint32(len(s.Nodes))
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Add, Sort: logic.BV64, Args: []uint32{x, y}}, logic.Node{Op: logic.Sub, Sort: logic.BV64, Args: []uint32{i, y}})
		return i + 1
	}
	a, b := cancel(cancel(0, 1), 1), cancel(0, 2)
	s.Conclusion = uint32(len(s.Nodes))
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{a, b}})
	proof := exercise(t, request("two", goal(t, s)), engine.Candidate)
	s.Nodes[b].Args[1] = 1
	changed := goal(t, s)
	exercise(t, request("changed", changed), engine.Witness)
	if _, err := certificate.Check(t.Context(), changed, proof.Artifact.Bytes); err == nil {
		t.Fatal("accepted different goal")
	}
}

func TestScope(t *testing.T) {
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}, Assumptions: []uint32{0}}
	claim := goal(t, s)
	a := exercise(t, request("assume", claim), engine.Candidate)
	s.Assumptions = nil
	naked := goal(t, s)
	exercise(t, request("removed", naked), engine.Witness)
	if _, err := certificate.Check(t.Context(), naked, a.Artifact.Bytes); err == nil {
		t.Fatal("escaped context")
	}
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 0}})
	s.Conclusion = 1
	s.Dependencies = []logic.ID{naked.ID()}
	b := exercise(t, request("refl", goal(t, s)), engine.Candidate)
	if _, err := certificate.Check(t.Context(), naked, b.Artifact.Bytes); err == nil {
		t.Fatal("discharged dependency")
	}
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Const, Sort: logic.Bool, Value: 1}, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{0, 2}})
	s.Assumptions = []uint32{0}
	s.Conclusion = 3
	exercise(t, request("conditional", goal(t, s)), engine.Unknown)
}

func TestLongChain(t *testing.T) {
	s := logic.Spec{Width: 64, Inputs: []logic.Sort{logic.Bool}, Nodes: []logic.Node{{Op: logic.Arg, Sort: logic.Bool}}}
	for i := uint32(1); i <= logic.MaxItems-2; i++ {
		s.Nodes = append(s.Nodes, logic.Node{Op: logic.Not, Sort: logic.Bool, Args: []uint32{i - 1}})
	}
	s.Nodes = append(s.Nodes, logic.Node{Op: logic.Eq, Sort: logic.Bool, Args: []uint32{logic.MaxItems - 2, 0}})
	s.Conclusion = logic.MaxItems - 1
	r := request("deep", goal(t, s))
	r.Budget = 30 * time.Second
	exercise(t, r, engine.Candidate)
	ctx, cancel := context.WithCancel(t.Context())
	cancel()
	if a := (Runner{}).Run(ctx, r); a.Status != engine.Cancelled {
		t.Fatal(a)
	}
	r.Allowed = engine.Lean
	if a := (Runner{}).Run(t.Context(), r); a.Status != engine.Error {
		t.Fatal(a)
	}
}
