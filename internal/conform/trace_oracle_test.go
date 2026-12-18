package conform

import (
	"os"
	"os/exec"
	"path/filepath"
	"testing"
)

func TestTraceOracleHistories(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean required")
	}
	dir, m := traceFixture(t)
	// Choose a hidden bit once. Each observation is individually legal, but
	// a history cannot change its bit. Only Go will do so on trace two.
	spec := `
abbrev TraceState := String
def traceInitial (_ : List String) : List TraceState := ["1","0"]
def traceNext (s : TraceState) (_ : String) (_ : List String) (obs : List String) : List TraceState :=
  if obs == ["returned",s,"true"] || obs == ["returned",s] then [s] else []
`
	bug := `package quota
 type Quota struct{Remaining uint64}
 func(q Quota)Take(n uint64)(Quota,bool){
 if q.Remaining==0{return Quota{1},true}
 return Quota{0},true
 }
 func(q Quota)Reset()Quota{return Quota{1}}
 `
	if err := os.WriteFile(filepath.Join(dir, "quota.go"), []byte(bug), 0600); err != nil {
		t.Fatal(err)
	}
	opts := TraceOptions{Traces: 2, Depth: 2, Oracle: &spec,
		Initial: func(trace int) ([]string, error) { return []string{"0"}, nil },
		Enabled: func(trace, step int, state []string) ([]Action, error) {
			if trace == 1 {
				return []Action{{Method: "Quota.Reset"}}, nil
			}
			return []Action{{"Quota.Take", []string{"0"}}}, nil
		}}
	out, err := m.Run(t.Context(), dir, opts)
	if err != nil || out.First == nil || out.First.Trace != 2 || out.First.Step != 2 || out.Oracle.Backend != "go" || out.Completed != 1 || out.Compared != 4 || out.First.Before[0] != "0" || out.First.GoBefore[0] != "1" {
		t.Fatal(out, err)
	}
}
