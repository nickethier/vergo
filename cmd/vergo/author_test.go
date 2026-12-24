package main

import (
	"bytes"
	"encoding/json"
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
	"github.com/nickethier/vergo/internal/testutil"
)

func authorTestModule(t *testing.T) string {
	t.Helper()
	t.Setenv("GOWORK", "off")
	root := t.TempDir()
	writeAuthorTestFile(t, root, "go.mod", testutil.GoMod("example.test/author"))
	return root
}

func writeAuthorTestFile(t *testing.T, root, name, source string) {
	t.Helper()
	file := filepath.Join(root, name)
	if err := os.MkdirAll(filepath.Dir(file), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(file, []byte(source), 0644); err != nil {
		t.Fatal(err)
	}
}

func readAuthorTestFile(t *testing.T, root, name string) string {
	t.Helper()
	data, err := os.ReadFile(filepath.Join(root, name))
	if err != nil {
		t.Fatal(err)
	}
	return string(data)
}

func requireAuthorCode(t *testing.T, err error, code string) {
	t.Helper()
	var failure *moduleFailure
	if !errors.As(err, &failure) || failure.Code != code {
		t.Fatalf("expected %s, got %v", code, err)
	}
}

func TestAuthorSharedContract(t *testing.T) {
	root := authorTestModule(t)
	for _, pkg := range []string{"lex", "lex2"} {
		writeAuthorTestFile(t, root, pkg+"/letters.go", "package "+pkg+"\nfunc isLetter(b byte) bool { return b >= 'A' && b <= 'Z' }\n")
	}

	inspected, human, err := explainModule(root, []string{"./lex:isLetter"})
	if err != nil {
		t.Fatal(err)
	}
	r := inspected.(*authorReport)
	if r.Package != "example.test/author/lex" || r.LeanSignature != "def implementation (b : Nat) : Bool" ||
		!strings.Contains(human, "func isLetter(b byte) bool") || !strings.Contains(human, "0 through 255") ||
		len(r.Obligations) == 0 || r.Obligations[0].Location.File != "lex/letters.go" {
		t.Fatalf("unexpected inspection %+v\n%s", r, human)
	}
	if _, err := os.Stat(filepath.Join(root, manifest.Filename)); !os.IsNotExist(err) {
		t.Fatalf("contract-free inspection created files: %v", err)
	}
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}

	first, _, err := addModule(root, []string{"./lex:isLetter", "--name", "first"})
	if err != nil {
		t.Fatal(err)
	}
	a := first.(*authorReport)
	if a.Name != "first" || a.Package != r.Package || len(a.Created) != 2 {
		t.Fatalf("unexpected add result %+v", a)
	}
	if placeholder := readAuthorTestFile(t, root, a.Contract); !strings.Contains(placeholder, "def Contract : Prop :=\n  False") {
		t.Fatal(placeholder)
	}
	if placeholder := readAuthorTestFile(t, root, a.Proof); !strings.Contains(placeholder, "fail \"Incomplete proof.") {
		t.Fatal(placeholder)
	}

	contract := "import Model\ndef Contract : Prop := ∀ n : Nat, n < 256 → implementation n = decide (65 ≤ n ∧ n ≤ 90)\n"
	proof := "edited proof"
	writeAuthorTestFile(t, root, a.Contract, contract)
	writeAuthorTestFile(t, root, a.Proof, proof)
	_, _, err = addModule(root, []string{"./lex:isLetter", "--name", "first"})
	requireAuthorCode(t, err, "target_exists")
	second, _, err := addModule(root, []string{"--name", "second", "example.test/author/lex2:isLetter", "--contract", "./" + a.Contract})
	if err != nil {
		t.Fatal(err)
	}
	b := second.(*authorReport)
	if b.Package != "example.test/author/lex2" || b.Contract != a.Contract || b.Proof == a.Proof ||
		!slices.Equal(b.Created, []string{b.Proof}) ||
		readAuthorTestFile(t, root, a.Contract) != contract || readAuthorTestFile(t, root, a.Proof) != proof {
		t.Fatalf("shared files were changed or misbound: %+v", b)
	}
	f, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	if len(f.Targets) != 2 || f.Targets[1].Contract != a.Contract || f.Targets[1].Package != b.Package {
		t.Fatal(f.Targets)
	}

	if err := os.Remove(filepath.Join(root, a.Contract)); err != nil {
		t.Fatal(err)
	}
	got, _, err := explainModule(root, []string{"first"})
	if err != nil {
		t.Fatal(err)
	}
	explained := got.(*authorReport)
	if explained.LeanSignature != r.LeanSignature || !slices.Equal(explained.MissingFiles, []string{a.Contract}) {
		t.Fatalf("unexpected inspection with missing contract %+v", explained)
	}
}

func TestAuthorMethods(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "state.go", `package example
type State struct { Count uint64 }
func (s State) Add(n uint64) State { s.Count += n; return s }
func (s State) Reset() (State, bool) { return State{}, s.Count != 0 }
func (s *State) Clear() { s.Count = 0 }
func (s *State) CopyFrom(other *State) { s.Count = other.Count }
func unsupported(s []string) []string { return s[1:] }
`)
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:State.Add", "--name", "add"})
	if err != nil {
		t.Fatal(err)
	}
	add := item.(*authorReport)
	if add.GoDeclarations[0].Declaration != "func (s State) Add(n uint64) State" || !strings.Contains(add.LeanSignature, "BitVec 64") {
		t.Fatal(add)
	}
	methods := []string{".", "-machine", "State.Add,State.Reset"}
	item, _, err = addModule(root, append(slices.Clone(methods), "--name", "state"))
	if err != nil {
		t.Fatal(err)
	}
	machine := item.(*authorReport)
	if len(machine.GoDeclarations) != 2 || !strings.Contains(machine.LeanSignature, "Machine.dispatch") ||
		!strings.Contains(machine.GoDeclarations[0].LeanSignature, "Machine.T_Add.implementation") ||
		!strings.Contains(machine.GoDeclarations[1].LeanSignature, "Machine.T_Reset.implementation") {
		t.Fatalf("missing machine signatures: %+v", machine)
	}
	item, _, err = explainModule(root, methods)
	if err != nil {
		t.Fatal(err)
	}
	explained := item.(*authorReport)
	if !slices.ContainsFunc(explained.Obligations, func(site core.Obligation) bool { return site.ID == "State.Reset.preserve" }) {
		t.Fatalf("missing preservation obligation: %v", explained.Obligations)
	}

	if _, _, err := addModule(root, []string{".:State.Clear", "--name", "clear"}); err != nil {
		t.Fatal(err)
	}
	if _, human, err := explainModule(root, []string{".:State.CopyFrom"}); err != nil || !strings.Contains(human, "object identities") {
		t.Fatalf("memory boundary: %s %v", human, err)
	}
	_, _, err = addModule(root, []string{".:unsupported", "--name", "blocked"})
	requireAuthorCode(t, err, "unsupported_target")
	if _, err := os.Stat(filepath.Join(root, "verify", "blocked")); !os.IsNotExist(err) {
		t.Fatalf("unsupported target changed workspace: %v", err)
	}
}

func TestAuthorRefusesOverwriteAndEscapes(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "p.go", "package p\nfunc Small(b byte) bool { return b < 32 }\n")
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	original := readAuthorTestFile(t, root, manifest.Filename)
	proof := "verify/test/Proof.lean"
	writeAuthorTestFile(t, root, proof, "existing work")
	_, _, err := addModule(root, []string{".:Small", "--name", "test"})
	requireAuthorCode(t, err, "file_exists")
	if readAuthorTestFile(t, root, proof) != "existing work" || readAuthorTestFile(t, root, manifest.Filename) != original {
		t.Fatal("overwrote existing files")
	}
	if _, err := os.Stat(filepath.Join(root, "verify/test/Contract.lean")); !os.IsNotExist(err) {
		t.Fatalf("did not roll back contract creation: %v", err)
	}

	outside := t.TempDir()
	writeAuthorTestFile(t, outside, "Shared.lean", "existing external contract")
	if err := os.Symlink(outside, filepath.Join(root, "verify", "escape")); err != nil {
		t.Skipf("symlink unavailable: %v", err)
	}
	_, _, err = addModule(root, []string{".:Small", "--name", "escape"})
	requireAuthorCode(t, err, "scaffold_write_failed")
	_, _, err = addModule(root, []string{".:Small", "--name", "other", "--contract", "verify/escape/Shared.lean"})
	requireAuthorCode(t, err, "file_unavailable")
	entries, err := os.ReadDir(outside)
	if err != nil || len(entries) != 1 || readAuthorTestFile(t, root, manifest.Filename) != original {
		t.Fatalf("escaped module directory: %v %v", entries, err)
	}
}

func TestAuthorBuiltInHelper(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "move.go", `package example
type Pool struct { A, B uint64 }
func Move(p Pool, n uint64) (Pool, bool) {
	if p.A < n || n > ^uint64(0) - p.B { return p, false }
	return Pool{p.A - n, p.B + n}, true
}
func MoveTwice(p Pool, n, m uint64) (Pool, bool, bool) {
	q, first := Move(p, n)
	r, second := Move(q, m)
	return r, first, second
}
`)
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	args := []string{".:MoveTwice", "--name", "twice", "--profile", "sequence"}
	_, _, err := addModule(root, args)
	requireAuthorCode(t, err, "missing_file")
	file := "verify/Move.lean"
	writeAuthorTestFile(t, root, file, "import Contract\n")
	item, _, err := addModule(root, append(args, "--helper-proof", "move="+file))
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	if r.Contract != "" || !slices.Equal(r.Created, []string{r.Proof}) || !slices.Equal(r.HelperProofs, []string{"move=" + file}) {
		t.Fatalf("built-in contract or helper incorrectly bound: %+v", r)
	}
}

func TestAuthorScaffoldFailsLeanCheck(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "p.go", "package p\nfunc Small(b byte) bool { return b < 32 }\n")
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:Small", "--name", "small"})
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	t.Chdir(root)
	var out bytes.Buffer
	err = run([]string{"check", "-profile", "auto", "-func", "Small", "-contract", r.Contract, "-proof", r.Proof}, &out)
	if err == nil || !strings.Contains(out.String(), "Incomplete proof.") {
		t.Fatalf("expected deliberate scaffold failure, got %v\n%s", err, out.String())
	}
}

func TestAuthorSignedInterfaces(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "p.go", `package p
func Fits(r rune, n int, limit int64) bool { return int64(r) <= int64(n) && int64(n) <= limit }
`)
	writeAuthorTestFile(t, root, "Contract.lean", "import Model\ndef Contract : Prop := True\n")
	t.Chdir(root)
	t.Setenv("GOOS", "linux")
	for _, tt := range []struct {
		arch, intMin, intMax string
		bits                 int
	}{
		{"386", "-2147483648", "2147483647", 32},
		{"amd64", "-9223372036854775808", "9223372036854775807", 64},
	} {
		t.Run(tt.arch, func(t *testing.T) {
			t.Setenv("GOARCH", tt.arch)
			result, _, err := explainModule(root, []string{".:Fits"})
			if err != nil {
				t.Fatal(err)
			}
			r := result.(*authorReport)
			info := r.RenderInterfaces.Functions[0]
			if info.Bits != tt.bits || info.LeanResult != "Bool" || len(info.Binders) != 3 {
				t.Fatalf("unexpected rendering plan %+v", info)
			}
			for i, bound := range []struct {
				goType, min, max string
				width            int
			}{
				{"int32", "-2147483648", "2147483647", 32},
				{"int", tt.intMin, tt.intMax, tt.bits},
				{"int64", "-9223372036854775808", "9223372036854775807", 64},
			} {
				b := info.Binders[i].Value
				if b.GoType != bound.goType || b.LeanType != "Int" || b.Min != bound.min || b.Max != bound.max || b.Width != bound.width {
					t.Fatalf("binder %d: %+v, want %+v", i, b, bound)
				}
			}
			if len(r.DomainAssumptions) != 3 {
				t.Fatalf("missing signed domains: %v", r.DomainAssumptions)
			}
			var out bytes.Buffer
			if err := run([]string{"obligations", "-profile", "auto", "-func", "Fits", "-contract", "Contract.lean"}, &out); err != nil {
				t.Fatal(err)
			}
			var report engineResult
			if err := json.Unmarshal(out.Bytes(), &report); err != nil || !report.validRendering(0) {
				t.Fatalf("invalid rendering evidence: %v\n%s", err, out.String())
			}
			got, err := json.Marshal(report.Interfaces)
			want, wantErr := json.Marshal(r.RenderInterfaces)
			if err != nil || wantErr != nil || !bytes.Equal(got, want) {
				t.Fatalf("obligations rendering differs from explain\ngot %s\nwant %s", got, want)
			}
		})
	}
}

func TestAuthorLoopBudget(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "loops.go", `package loops
func Combine(x uint64) uint64 {
	for i := 0; i < 2; i++ {
		for j := 0; j < i; j++ {
			x++
		}
	}
	return x
}
`)
	item, human, err := explainModule(root, []string{".:Combine"})
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	if !strings.Contains(r.LeanSignature, "(fuel : Nat) : Step") || !strings.Contains(human, "implementation_stable") {
		t.Fatalf("missing budget guidance: %s", human)
	}
	sites := map[int]bool{}
	for _, o := range r.Obligations {
		if o.Kind == "budget" {
			sites[o.Location.Line] = true
		}
	}
	if len(sites) != 2 || !sites[3] || !sites[4] {
		t.Fatalf("expected distinct header sites at lines 3 and 4, got %v", sites)
	}
}

func TestAuthorArrayDomain(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "arrays.go", `package arrays
func Replace(a [4]byte, i int, v byte) [4]byte {
	a[i] = v
	return a
}
`)
	_, human, err := explainModule(root, []string{".:Replace"})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(human, "exactly 4 elements of type uint8") || strings.Contains(human, "visible slice contents") {
		t.Fatalf("unexpected array guidance: %s", human)
	}
}

func TestAuthorStringDomain(t *testing.T) {
	root := authorTestModule(t)
	writeAuthorTestFile(t, root, "text.go", `package text
func Tail(s string, i int) string {return s[i:]}
`)
	item, human, err := explainModule(root, []string{".:Tail"})
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	if !strings.Contains(human, "Invalid UTF-8 is allowed") || strings.Contains(human, "visible slice contents") || !strings.Contains(r.LeanSignature, "List (BitVec 8)") {
		t.Fatalf("unexpected string guidance: %s", human)
	}
	if len(r.Obligations) != 2 || r.Obligations[0].Kind != "bounds" || r.Obligations[0].Location.Line != 2 {
		t.Fatalf("missing slice bounds: %+v", r.Obligations)
	}
}
