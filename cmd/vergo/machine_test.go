package main

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

const reservationMethods = "State.Reserve,State.Commit,State.Release,State.Cancel"

func TestMachineSelection(t *testing.T) {
	for _, bad := range []string{"", "State", "State.", "State.Step,State.Step", "State.Step,"} {
		var a request
		if err := a.parse([]string{"emit", "-machine", bad}); err == nil {
			t.Errorf("accepted %q", bad)
		}
	}
	for _, extra := range [][]string{{"-func", "State.Commit"}, {"-profile", "scalar"}, {"-spec", "move"}, {"-helper-proof", "Proof.lean"}} {
		var a request
		if err := a.parse(append([]string{"emit", "-machine", reservationMethods}, extra...)); err == nil {
			t.Errorf("accepted %v", extra)
		}
	}
}

func TestMachineCLI(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	root, err := filepath.Abs("../../examples/reservation")
	if err != nil {
		t.Fatal(err)
	}
	data, err := os.ReadFile(filepath.Join(root, "state.go"))
	if err != nil {
		t.Fatal(err)
	}
	t.Setenv("GOWORK", "off")
	t.Setenv("GOOS", "linux")
	t.Chdir(t.TempDir())
	write := func(file, src string) {
		t.Helper()
		if err := os.WriteFile(file, []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", testutil.GoMod("example.org/reservation"))
	write("state.go", string(data))
	base := []string{"-machine", reservationMethods}
	spec := append(base, "-contract", filepath.Join(root, "Contract.lean"))
	args := append(spec, "-proof", filepath.Join(root, "Proof.lean"))
	for _, arch := range []string{"386", "amd64"} {
		t.Setenv("GOARCH", arch)
		replayCheck(t, "model_proved", args...)
	}
	runOutput := func(action string, args []string) []byte {
		t.Helper()
		var b bytes.Buffer
		if err := run(append([]string{action}, args...), &b); err != nil {
			t.Fatalf("%s: %v %.500s", action, err, b.String())
		}
		return b.Bytes()
	}
	type packet struct {
		IR      string            `json:"ir_sha256"`
		Methods map[string]string `json:"method_ir_sha256"`
		Modules map[string]string
		Sites   []core.Obligation `json:"obligations"`
	}
	readPacket := func() packet {
		var p packet
		if err := json.Unmarshal(runOutput("obligations", spec), &p); err != nil {
			t.Fatal(err)
		}
		return p
	}
	var validation report
	if err := json.Unmarshal(runOutput("validate", base), &validation); err != nil || validation.Status != "translation_validated" {
		t.Fatalf("validate: %v %s", err, validation.Status)
	}
	before := readPacket()
	if before.IR != validation.IR {
		t.Fatal("extraction changed between validation and obligations")
	}
	var roots []*core.Program
	if err := json.Unmarshal(runOutput("extract", base), &roots); err != nil {
		t.Fatal(err)
	}
	raw, err := json.Marshal(roots)
	if err != nil || len(roots) != 4 || len(before.Methods) != 4 || digest(raw) != before.IR {
		t.Fatal("missing machine digest or root")
	}
	seen := map[string]bool{}
	for _, site := range before.Sites {
		if site.Kind == "preservation" && (site.Location.Origin != "function" || site.Location.File != "state.go" || site.Location.Line < 1) {
			t.Fatalf("invalid method location: %+v", site)
		}
		if seen[site.ID] {
			t.Fatal("duplicate site", site.ID)
		}
		seen[site.ID] = true
	}
	for _, p := range roots {
		data, err := json.Marshal(p)
		if err != nil || digest(data) != before.Methods[p.Function] || !seen[p.Function+".preserve"] {
			t.Fatalf("missing evidence for %s", p.Function)
		}
	}
	if before.Modules["Trace"] == "" || before.Modules["Audit"] == "" {
		t.Fatal("incomplete proof packet")
	}
	if _, out, err := check.Run(string(runOutput("emit", args))); err != nil {
		t.Fatalf("export: %v %.500s", err, out)
	}
	// Change only the last method. Checking just the first method would miss this.
	write("state.go", strings.Replace(string(data), "s.Held = 0", "s.Held = 1", 1))
	after := readPacket()
	for name, h := range before.Methods {
		if (h != after.Methods[name]) != (name == "State.Cancel") {
			t.Fatal("unexpected IR change", name)
		}
	}
	if before.IR == after.IR || before.Modules["Contract"] != after.Modules["Contract"] {
		t.Fatal("mutation did not isolate machine from contract")
	}
	bad := replayCheck(t, "unknown", args...)
	if !strings.Contains(bad.Diagnostics, "Proof.lean:") {
		t.Fatalf("expected failed lifecycle proof %.400s", bad.Diagnostics)
	}
}

func TestMachineTransitiveAudit(t *testing.T) {
	var packet struct{ Modules map[string]string }
	mutableJSON(t, "obligations", []string{"-machine", "Addr.Next,Addr.Prev", "-pkg", "net/netip", "-contract", "../../stdlib/net/netip/Addr.lean"}, &packet)
	// The two methods reach the same nested helper at different positions.
	audit := packet.Modules["Audit"]
	for _, ns := range []string{
		"Machine.T_Next", "Machine.T_Next.Callee0.Callee0",
		"Machine.T_Prev", "Machine.T_Prev.Callee1.Callee0",
	} {
		if !strings.Contains(audit, ns+".Agreement") || !strings.Contains(audit, ns+".validated") {
			t.Fatalf("missing %s in %s", ns, audit)
		}
	}
}
