package main

import (
	"bytes"
	"encoding/json"
	"os"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/manifest"
)

const receiverRecord = `package example
type Mark uint16
type Header struct { Sequence uint64; Mark Mark }
`

func TestReadOnlyReceiverAuthoring(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeVerifyFixture(t, "header.go", receiverRecord+`
func (h *Header) Accepts() bool { return h.Mark == 32768 }
func (h Header) Value() Mark { return h.Mark }
func (h *Header) Store() Mark { h.Mark = 32768; return h.Mark }
`)
	scan, status, err := scanJSON(t, ".")
	if err != nil || status != "ok" || scan.Stats.Candidates != 3 || scan.Stats.Blocked != 0 {
		t.Fatalf("unexpected scan result %s: %+v (%v)", status, scan, err)
	}
	var pointer, value, store core.DiscoveredSymbol
	for _, symbol := range scan.Packages[0].Symbols {
		switch symbol.Selector {
		case "Header.Accepts":
			pointer = symbol
		case "Header.Value":
			value = symbol
		case "Header.Store":
			store = symbol
		}
	}
	if pointer.Status != "candidate" || !pointer.ReadOnlyReceiver || pointer.QualifiedName != "(*example.test/author.Header).Accepts" ||
		value.Status != "candidate" || value.ReadOnlyReceiver || store.Status != "candidate" || store.ReadOnlyReceiver || !store.WritableReceiver {
		t.Fatalf("unexpected receiver symbols: %+v, %+v, %+v", pointer, value, store)
	}
	var human bytes.Buffer
	if err := run([]string{"scan", "--all", "."}, &human); err != nil || strings.Count(human.String(), core.ReadOnlyReceiverAssumption) != 1 {
		t.Fatalf("missing scan domain: %v\n%s", err, &human)
	}
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:Header.Accepts", "--name", "accepts"})
	if err != nil {
		t.Fatal(err)
	}
	added := item.(*authorReport)
	if contract := readAuthorTestFile(t, root, added.Contract); !strings.Contains(contract, "-- "+core.ReadOnlyReceiverAssumption) {
		t.Fatalf("missing contract scaffold domain:\n%s", contract)
	}
	item, explanation, err := explainModule(root, []string{"accepts"})
	if err != nil {
		t.Fatal(err)
	}
	explained := item.(*authorReport)
	if strings.Count(explanation, core.ReadOnlyReceiverAssumption) != 1 ||
		!slices.Contains(explained.DomainAssumptions, core.ReadOnlyReceiverAssumption) ||
		!explained.RenderInterfaces.Functions[0].ReadOnlyReceiver ||
		explained.ModelAssumptions[core.ReadOnlyReceiverAssumptionKey] != core.ReadOnlyReceiverAssumption {
		t.Fatalf("missing explain domain:\n%s\n%+v", explanation, explained)
	}
}

func TestReadOnlyReceiverVerification(t *testing.T) {
	requireLeanForVerify(t)
	root := authorTestModule(t)
	t.Chdir(root)
	const caller = "\nfunc (h *Header) Accepts() bool { return h.Matches() }\n"
	const callee = "package example\nfunc (h *Header) Matches() bool { return h.Mark == 32768 }\n"
	writeVerifyFixture(t, "header.go", receiverRecord+caller)
	writeVerifyFixture(t, "match.go", callee)
	writeVerifyFixture(t, "Contract.lean", `import Model
def Contract : Prop := ∀ h : GoRecords.Header, implementation h = (h.f_Mark == 32768)
`)
	writeVerifyFixture(t, "Proof.lean", `import Contract
theorem proved : Contract := by
  intro h
  rfl
`)
	writeVerifyFixture(t, manifest.Filename, `version: 1
platforms: [linux/amd64]
targets:
  - name: accepts
    package: .
    func: Header.Accepts
    profile: auto
    contract: Contract.lean
    proof: Proof.lean
`)
	verified, err := runVerificationJSON(t, "verify")
	if err != nil || verified.Passed != 1 {
		t.Fatalf("receiver check failed with %v: %+v", err, verified.Checks)
	}
	checked := verified.Checks[0]
	var proof engineResult
	if err := json.Unmarshal(checked.Report, &proof); err != nil || !proof.validRendering(0) ||
		proof.ModelAssumptions[core.ReadOnlyReceiverAssumptionKey] != core.ReadOnlyReceiverAssumption {
		t.Fatalf("missing check receiver evidence (%v): %+v", err, proof)
	}
	boundary := proof.Interfaces.Functions[0]
	if !boundary.ReadOnlyReceiver || len(boundary.Callees) != 1 || !boundary.Callees[0].ReadOnlyReceiver {
		t.Fatalf("missing caller or callee receiver domain: %+v", boundary)
	}
	if _, err := renderingDigest(*proof.Interfaces, nil, proof.IR, proof.Modules["Model"]); err == nil {
		t.Fatal("recorded proof fingerprint for a receiver without its domain")
	}
	var human bytes.Buffer
	if err := run([]string{"status"}, &human); err != nil || !strings.Contains(human.String(), core.ReadOnlyReceiverAssumption) {
		t.Fatalf("missing status domain: %v\n%s", err, &human)
	}

	validReceipt, err := os.ReadFile(checked.Receipt)
	if err != nil {
		t.Fatal(err)
	}
	var receipt verificationReceipt
	if err := json.Unmarshal(validReceipt, &receipt); err != nil {
		t.Fatal(err)
	}
	var raw map[string]json.RawMessage
	if err := json.Unmarshal(receipt.Check.Report, &raw); err != nil {
		t.Fatal(err)
	}
	delete(raw, "model_assumptions")
	receipt.Check.Report, err = json.Marshal(raw)
	if err != nil {
		t.Fatal(err)
	}
	badReceipt, err := json.Marshal(receipt)
	if err != nil {
		t.Fatal(err)
	}
	writeVerifyFixture(t, checked.Receipt, string(badReceipt))
	invalid, err := runVerificationJSON(t, "status")
	if err == nil || invalid.Passed != 0 || invalid.Checks[0].ErrorCode != "invalid_receipt" {
		t.Fatalf("missing domain remained current: %+v (%v)", invalid, err)
	}
	writeVerifyFixture(t, checked.Receipt, string(validReceipt))

	assertStale := func() {
		t.Helper()
		stale, err := runVerificationJSON(t, "status")
		if err == nil || stale.Passed != 0 || stale.Checks[0].Freshness != "stale" || stale.Checks[0].ErrorCode != "stale_receipt" {
			t.Fatalf("receiver edit did not stale the receipt: %+v (%v)", stale, err)
		}
	}
	writeVerifyFixture(t, "header.go", receiverRecord+strings.Replace(caller, "*Header", "Header", 1))
	writeVerifyFixture(t, "match.go", strings.Replace(callee, "*Header", "Header", 1))
	assertStale()
	var obligations bytes.Buffer
	if err := run([]string{"obligations", "-profile", "auto", "-func", "Header.Accepts", "-contract", "Contract.lean"}, &obligations); err != nil {
		t.Fatal(err)
	}
	var value engineResult
	if err := json.Unmarshal(obligations.Bytes(), &value); err != nil || !value.validRendering(0) ||
		value.IR == proof.IR || value.InterfacesSHA256 == proof.InterfacesSHA256 || value.Interfaces.Functions[0].ReadOnlyReceiver {
		t.Fatalf("value receiver reused pointer evidence (%v): %+v", err, value)
	}

	writeVerifyFixture(t, "header.go", receiverRecord+caller)
	writeVerifyFixture(t, "match.go", strings.Replace(callee, "32768", "65535", 1))
	assertStale()
	failed, err := runVerificationJSON(t, "verify")
	if err == nil || failed.Passed != 0 || len(failed.Checks) != 1 {
		t.Fatalf("callee drift unexpectedly passed: %+v (%v)", failed, err)
	}
	failure := failed.Checks[0]
	var failedProof engineResult
	if failure.ErrorCode != "proof_error" || failure.Eligibility != "eligible" ||
		json.Unmarshal(failure.Report, &failedProof) != nil || !failedProof.validRendering(0) ||
		failedProof.IR == proof.IR || failedProof.InterfacesSHA256 == proof.InterfacesSHA256 ||
		!slices.ContainsFunc(failedProof.Diagnostics, func(d check.Diagnostic) bool { return d.Module == "Proof" }) {
		t.Fatalf("callee drift did not fail the unchanged caller proof: %+v (%v)", failure, err)
	}
}

func TestWritableReceiverAuthoring(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeVerifyFixture(t, "header.go", receiverRecord+`
func (h *Header) SetMark(v Mark) { h.Mark=v }
`)
	scan, _, err := scanJSON(t, ".")
	if err != nil || scan.Stats.Candidates != 1 || !scan.Packages[0].Symbols[0].WritableReceiver {
		t.Fatalf("scan: %+v %v", scan, err)
	}
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:Header.SetMark", "--name", "set-mark"})
	if err != nil {
		t.Fatal(err)
	}
	if !strings.Contains(readAuthorTestFile(t, root, item.(*authorReport).Contract), core.WritableReceiverAssumption) {
		t.Fatal("missing contract domain")
	}
	item, human, err := explainModule(root, []string{"set-mark"})
	if err != nil {
		t.Fatal(err)
	}
	report := item.(*authorReport)
	if !strings.Contains(human, core.WritableReceiverAssumption) || !report.RenderInterfaces.Functions[0].WritableReceiver || report.ModelAssumptions[core.WritableReceiverAssumptionKey] != core.WritableReceiverAssumption {
		t.Fatalf("missing domain: %s", human)
	}
	if _, err := renderingDigest(report.RenderInterfaces, nil, "ir", "model"); err == nil {
		t.Fatal("accepted missing domain")
	}
}

func TestRenderingRejectsInconsistentReceiverTrees(t *testing.T) {
	type boundary = core.RenderInterface
	read := boundary{ReadOnlyReceiver: true}
	write := boundary{WritableReceiver: true}
	record := func(name string) core.RenderValue { return core.RenderValue{GoType: "record:" + name} }
	self := []core.RenderBinder{{Value: record("p.T")}}
	other := []core.RenderBinder{{Value: record("p.U")}}
	state := []core.RenderValue{record("p.T")}
	for _, tc := range []struct {
		name          string
		root          boundary
		reads, writes bool
	}{
		{"both domains", boundary{ReadOnlyReceiver: true, WritableReceiver: true}, true, true},
		{"nested write", boundary{Callees: []boundary{write}}, false, false},
		{"caller missing marker", boundary{Callees: []boundary{read}}, true, false},
		{"reader calls writer", boundary{ReadOnlyReceiver: true, Binders: self, Callees: []boundary{{WritableReceiver: true, Binders: self, Results: state}}}, true, true},
		{"reader calls method of another type", boundary{ReadOnlyReceiver: true, Binders: self, Callees: []boundary{{ReadOnlyReceiver: true, Binders: other}}}, true, false},
		{"writer calls method of another type", boundary{WritableReceiver: true, Binders: self, Results: state, Callees: []boundary{{ReadOnlyReceiver: true, Binders: other}}}, true, true},
		{"writer without its state", boundary{WritableReceiver: true, Binders: self, Callees: []boundary{{}}}, false, true},
	} {
		t.Run(tc.name, func(t *testing.T) {
			assumptions := map[string]string{}
			if tc.reads {
				assumptions[core.ReadOnlyReceiverAssumptionKey] = core.ReadOnlyReceiverAssumption
			}
			if tc.writes {
				assumptions[core.WritableReceiverAssumptionKey] = core.WritableReceiverAssumption
			}
			plan := renderedInterfaces{Functions: []boundary{tc.root}}
			if _, err := renderingDigest(plan, assumptions, "ir", "model"); err == nil || !strings.Contains(err.Error(), "inconsistent receiver domains") {
				t.Fatalf("accepted inconsistent receiver domains: %v", err)
			}
		})
	}
}

func TestConditionalReceiverAuthoring(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeVerifyFixture(t, "header.go", receiverRecord+`
func (h *Header) Update(enable bool) (Mark, uint64) {
	mark := h.Mark
	if enable { h.Mark++ }
	return mark, h.Sequence
}
`)
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:Header.Update", "--name", "update"})
	if err != nil {
		t.Fatal(err)
	}
	report := item.(*authorReport)
	contract := readAuthorTestFile(t, root, report.Contract)
	if !strings.Contains(contract, "Go results in declaration order followed by the final receiver") {
		t.Fatalf("missing receiver layout in contract scaffold:\n%s", contract)
	}
	b := report.RenderInterfaces.Functions[0]
	if !b.WritableReceiver || len(b.Results) != 3 || b.Results[0].GoType != "uint16" || b.Results[1].GoType != "uint64" || !validReceiverTree(b) {
		t.Fatalf("incorrect receiver boundary: %+v", b)
	}
	b.Results = b.Results[:2]
	if validReceiverTree(b) {
		t.Fatal("accepted a receiver update without final state")
	}
}

func TestMemoryPairEvidence(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeVerifyFixture(t, "header.go", receiverRecord+`
func (h *Header) Copy(dst *Header){ *dst=*h }
`)
	var human bytes.Buffer
	if err := run([]string{"scan", "--all", "."}, &human); err != nil || !strings.Contains(human.String(), core.MemoryPairAssumption) {
		t.Fatalf("missing memory assumptions: %s %v", human.String(), err)
	}
	if err := manifest.Init(root); err != nil {
		t.Fatal(err)
	}
	item, _, err := addModule(root, []string{".:Header.Copy", "--name", "copy"})
	if err != nil {
		t.Fatal(err)
	}
	r := item.(*authorReport)
	if !strings.Contains(readAuthorTestFile(t, root, r.Contract), core.MemoryPairAssumption) {
		t.Fatal("missing scaffold assumptions")
	}
	plan := r.RenderInterfaces
	b := &plan.Functions[0]
	if !b.MemoryPair || !b.MayPanic || !validReceiverTree(*b) {
		t.Fatalf("incorrect memory interface: %+v", b)
	}
	if _, err := renderingDigest(plan, nil, "ir", "model"); err == nil {
		t.Fatal("accepted missing memory assumptions")
	}
	b.Results = b.Results[:1]
	if _, err := renderingDigest(plan, r.ModelAssumptions, "ir", "model"); err == nil {
		t.Fatal("accepted missing destination snapshot")
	}
}

// A receipt must say which results point to a new struct.
func TestNewStructReceipt(t *testing.T) {
	p, err := core.Load("../../testdata/conformance/m57_new", ".", "Split")
	if err != nil {
		t.Fatal(err)
	}
	_, root, err := core.RenderWithInterface(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	if err := validateRecordedReceiverDomain(p, root); err != nil {
		t.Fatal(err)
	}
	for _, results := range [][]int{nil, {0}, {0, 2}} {
		bad := root
		bad.NewResults = results
		if validateRecordedReceiverDomain(p, bad) == nil {
			t.Errorf("accepted new results %v", results)
		}
	}
}

func TestCompositionReceipt(t *testing.T) {
	for name, fixture := range map[string]string{
		"Risky": "m26_failure", "LateWrite": "m26_failure",
		"Tick": "m24_composition", "Update": "m24_composition", "Repeat": "m24_composition", "Score": "m24_composition",
		"Checked": "m54_pointers", "Value": "m54_pointers", "Hand": "m54_pointers", "Three": "m54_pointers",
		"Observe": "m27_readers", "Inspect": "m27_readers", "Sized": "m27_readers",
	} {
		p, err := core.Load("../../testdata/conformance/"+fixture, ".", name)
		if err != nil {
			t.Fatal(err)
		}
		_, root, err := core.RenderWithInterface(p, "auto")
		if err != nil || len(root.Callees) == 0 || !validReceiverTree(root) {
			t.Fatalf("%s: %v %+v", name, err, root)
		}
		if p.FailureState {
			bad := root
			bad.LeanResult += " × Bool"
			if validReceiverTree(bad) {
				t.Fatal("accepted incorrect failure result type")
			}
			bad = root
			bad.Adapter = "panic-outcome"
			if validReceiverTree(bad) || validateRecordedReceiverDomain(p, bad) == nil {
				t.Fatal("accepted missing failure state")
			}
		}
		for _, mutate := range []func(*core.RenderInterface){
			func(c *core.RenderInterface) { c.MayPanic = !c.MayPanic },
			func(c *core.RenderInterface) { c.Writable = true },
			func(c *core.RenderInterface) { c.MayExhaust = true },
			func(c *core.RenderInterface) { c.Adapter = "checked-option" },
			func(c *core.RenderInterface) { c.Results[0].Width = 8 },
			func(c *core.RenderInterface) { c.Binders[0].Padding = true },
			func(c *core.RenderInterface) { c.Binders[0].Value.LeanType = "Wrong" },
			func(c *core.RenderInterface) { c.Callees = []core.RenderInterface{{MemoryPair: true}} },
		} {
			b, err := json.Marshal(root)
			if err != nil {
				t.Fatal(err)
			}
			var bad core.RenderInterface
			if err := json.Unmarshal(b, &bad); err != nil {
				t.Fatal(err)
			}
			mutate(&bad.Callees[0])
			if validReceiverTree(bad) {
				t.Fatalf("%s accepted invalid helper %+v", name, bad.Callees[0])
			}
		}
	}
}

func TestRecordStoreEvidence(t *testing.T) {
	root := authorTestModule(t)
	t.Chdir(root)
	writeVerifyFixture(t, "header.go", receiverRecord+`
func write(a,b *Header){a.Sequence++; b.Sequence++}
func Observe(a,b,c,d *Header){write(a,d)}
`)
	p, err := core.Load(".", ".", "Observe")
	if err != nil {
		t.Fatal(err)
	}
	model, abi, err := core.RenderWithInterface(p, "auto")
	if err != nil || abi.MemoryRoots != 4 || !validReceiverTree(abi) {
		t.Fatalf("memory domain: %v", err)
	}
	if _, err := returnCoverage(abi, model); err == nil {
		t.Fatal("accepted shared state as pure return coverage")
	}
	assumptions := core.ModelAssumptions([]*core.Program{p})
	plan := renderedInterfaces{Functions: []core.RenderInterface{abi}}
	if _, err := renderingDigest(plan, assumptions, "", ""); err != nil {
		t.Fatal(err)
	}
	delete(assumptions, core.MemoryRootsAssumptionKey)
	if _, err := renderingDigest(plan, assumptions, "", ""); err == nil {
		t.Fatal("missing reference assumption")
	}
	for _, width := range []int{-1, 0, 1, 3, 5, int(^uint(0) >> 1)} {
		edited := abi
		edited.MemoryRoots = width
		if validReceiverTree(edited) {
			t.Fatalf("accepted forged memory width %d", width)
		}
	}
	abi.Results[3].GoType = "record:other.Header"
	if validReceiverTree(abi) {
		t.Fatal("accepted a foreign record domain")
	}
}
