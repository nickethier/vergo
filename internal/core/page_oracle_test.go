package core_test

import (
	"bytes"
	"encoding/json"
	"fmt"
	"os/exec"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

const pageOracleFixture = "../../testdata/pageoracle"
const pageOracleAudit = "\ntheorem checked : Agreement := validated\n#print axioms checked\n"

type pageOracleHeader struct {
	Ticket uint64
	Mark   uint16
	Stamp  uint16
	Span   uint32
}

type pageOracleObservation struct {
	Header        pageOracleHeader
	Parcel        [7]uint64
	RotatedParcel [7]uint64
}

type pageOracleCase struct {
	fields [4]uint64
	want   uint64
}

// Use the fixture's declared field order independently of the IR schema.
func (o pageOracleObservation) probe(receiver string, result int) pageOracleCase {
	h := o.Header
	if receiver == "RotatedParcel" {
		return pageOracleCase{[4]uint64{uint64(h.Mark), h.Ticket, uint64(h.Stamp), uint64(h.Span)}, o.RotatedParcel[result]}
	}
	return pageOracleCase{[4]uint64{uint64(h.Stamp), uint64(h.Mark), uint64(h.Span), h.Ticket}, o.Parcel[result]}
}

func (c pageOracleCase) leanLiteral() string {
	return fmt.Sprintf("⟨%d, %d, %d, %d⟩", c.fields[0], c.fields[1], c.fields[2], c.fields[3])
}

func nativePageObservations(t *testing.T, bits int) []pageOracleObservation {
	t.Helper()
	cmd := exec.Command("go", "test", "-count=1", "-run", "^TestNativePageOracle$", "-v", ".")
	cmd.Dir = pageOracleFixture
	raw, err := cmd.CombinedOutput()
	if err != nil {
		t.Fatalf("native %d-bit Go oracle: %v\n%s", bits, err, raw)
	}
	prefix := []byte(fmt.Sprintf("page-oracle/%d/: ", bits))
	for _, line := range bytes.Split(raw, []byte("\n")) {
		if data, ok := bytes.CutPrefix(line, prefix); ok {
			var observations []pageOracleObservation
			if err := json.Unmarshal(data, &observations); err != nil || len(observations) == 0 {
				t.Fatalf("native Go oracle: %v (%d observations)", err, len(observations))
			}
			return observations
		}
	}
	t.Fatalf("missing oracle output for %d-bit target:\n%.500s", bits, raw)
	return nil
}

func pageOracleProbes(receiver string, isBool bool, probes []pageOracleCase) string {
	resultType := "BitVec 16"
	if isBool {
		resultType = "Bool"
	}
	var b strings.Builder
	fmt.Fprintf(&b, "\nprivate def oracleCases : List (GoRecords.«%s» × %s) := [\n", receiver, resultType)
	for i, c := range probes {
		want := fmt.Sprint(c.want)
		if isBool {
			want = fmt.Sprint(c.want == 1)
		}
		comma := ","
		if i == len(probes)-1 {
			comma = ""
		}
		fmt.Fprintf(&b, "  (%s, %s)%s\n", c.leanLiteral(), want, comma)
	}
	b.WriteString("]\n")
	for _, impl := range []string{"implementation", "interpreted"} {
		fmt.Fprintf(&b, `
#eval show IO Unit from do
  for (header, expected) in oracleCases do
    let actual := %[1]s header
    unless actual == expected do
      throw (IO.userError s!"native oracle: %[1]s {repr header} expected {repr expected}, got {repr actual}")
`, impl)
	}
	return b.String()
}

func TestPageOracle(t *testing.T) {
	_, leanErr := exec.LookPath("lean")
	t.Setenv("GOOS", "linux")
	t.Setenv("GOWORK", "off")
	methods := []string{"IsStart", "IsMiddle", "IsFinish", "IsIndex", "IsKnown", "Code", "Sequence"}
	receivers := []string{"Parcel", "RotatedParcel"}
	var selectors []string
	for _, receiver := range receivers {
		for _, method := range methods {
			selectors = append(selectors, receiver+"."+method)
		}
	}
	for _, platform := range []struct {
		arch string
		bits int
	}{{"amd64", 64}, {"386", 32}} {
		t.Run(platform.arch, func(t *testing.T) {
			t.Setenv("GOARCH", platform.arch)
			observations := nativePageObservations(t, platform.bits)
			programs, err := core.LoadRoots(pageOracleFixture, ".", selectors)
			if err != nil {
				t.Fatal(err)
			}
			for i, p := range programs {
				t.Run(selectors[i], func(t *testing.T) {
					if p.Bits != platform.bits {
						t.Fatalf("expected target width %d, got %d", platform.bits, p.Bits)
					}
					receiver, result := receivers[i/len(methods)], i%len(methods)
					probes := make([]pageOracleCase, 0, len(observations))
					for _, o := range observations {
						c := o.probe(receiver, result)
						fields := make([]core.Value, len(c.fields))
						for j, field := range c.fields {
							fields[j].Word = field
						}
						checkEval(t, p, []core.Value{{Fields: fields}}, nil, c.want)
						probes = append(probes, c)
					}
					if leanErr != nil {
						t.Skip("Lean required for executable and quoted probes")
					}
					model, err := core.Render(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					leanProbes := pageOracleProbes(receiver, result < 5, probes)
					if _, out, err := check.Run(model + leanProbes + pageOracleAudit); err != nil {
						t.Fatalf("%v\n%.3000s", err, out)
					}
					if selectors[i] == "Parcel.IsKnown" {
						t.Run("translation_mutations", func(t *testing.T) {
							checkPageOracleMutations(t, p, model, leanProbes)
						})
					}
				})
			}
		})
	}
}

// Change the first classifier in the composed model. The shared corruption
// keeps the executable and interpreted paths in agreement and misclassifies
// the independently observed values 1 and 3.
func checkPageOracleMutations(t *testing.T, p *core.Program, model, probes string) {
	t.Helper()
	var namespace string
	for i, callee := range p.Callees {
		if callee.Function == "Parcel.IsStart" {
			namespace = core.CalleeNamespace(i)
			break
		}
	}
	start := "namespace " + namespace + "\n"
	end := "\nend " + namespace + "\n"
	before, body, found := strings.Cut(model, start)
	body, after, ended := strings.Cut(body, end)
	executable, quoted, cut := strings.Cut(body, "-- Agreement certificate")
	if namespace == "" || !found || !ended || !cut {
		t.Fatal("missing composed classifier in the generated model")
	}
	replace := func(source, old, replacement string) string {
		if strings.Count(source, old) != 1 {
			t.Fatalf("expected one mutation site for %q in:\n%s", old, source)
		}
		return strings.Replace(source, old, replacement, 1)
	}
	join := func(executable, quoted string) string {
		return before + start + executable + "-- Agreement certificate" + quoted + end + after
	}
	mutatedQuoted := replace(quoted, "(.val (1 : BitVec 16))", "(.val (3 : BitVec 16))")
	quotedOnly := join(executable, mutatedQuoted)
	if _, out, err := check.Run(quotedOnly + pageOracleAudit); err == nil || !strings.Contains(out, "tactic 'rfl' failed") {
		t.Fatalf("expected a quoted-only agreement failure: %v\n%.1500s", err, out)
	}
	shared := join(replace(executable, ".«f_Mark» = (1 : BitVec 16)", ".«f_Mark» = (3 : BitVec 16)"), mutatedQuoted)
	const mutantWitnesses = `
example : implementation ⟨0, 1, 0, 0⟩ = false := by decide
example : interpreted ⟨0, 1, 0, 0⟩ = false := by decide
example : implementation ⟨0, 3, 0, 0⟩ = true := by decide
example : interpreted ⟨0, 3, 0, 0⟩ = true := by decide
`
	if _, out, err := check.Run(shared + mutantWitnesses + pageOracleAudit); err != nil {
		t.Fatalf("shared mutation should type-check and preserve agreement: %v\n%.1500s", err, out)
	}
	if _, out, err := check.Run(shared + probes + pageOracleAudit); err == nil ||
		!strings.Contains(out, "native oracle: implementation") || !strings.Contains(out, "native oracle: interpreted") {
		t.Fatalf("expected the native oracle to reject both corrupted paths: %v\n%.1500s", err, out)
	}
}
