package traceval

import (
	"bytes"
	"embed"
	"encoding/json"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
	"time"
)

// specs holds engine.qnt and one module per protocol. Each protocol module
// defines State, Event, initial and transition(State, Event): Set[State].
//
//go:embed specs/*.qnt
var specs embed.FS

// Verdict is the outcome of validating one trace against a spec.
type Verdict struct {
	Permitted bool
	Ops       int
	Elapsed   time.Duration // wall time of the quint run, including startup
	Detail    string        // human-readable diagnosis when rejected
}

// Check asks Quint whether the trace is permitted by the named spec module.
// Generated .qnt/.itf files live in tb.TempDir() and vanish with the test.
func (t *Trace) Check(tb testing.TB, spec string) Verdict {
	tb.Helper()
	dir := tb.TempDir()
	for _, name := range []string{"engine", spec} {
		src, err := specs.ReadFile("specs/" + name + ".qnt")
		if err != nil {
			tb.Fatalf("traceval: %v", err)
		}
		if err := os.WriteFile(filepath.Join(dir, name+".qnt"), src, 0o600); err != nil {
			tb.Fatal(err)
		}
	}
	ops, preds := t.sorted()
	segs := segments(ops, preds)
	file := filepath.Join(dir, "check.qnt")
	if err := os.WriteFile(file, []byte(generate(spec, segs)), 0o600); err != nil {
		tb.Fatal(err)
	}

	for _, n := range []string{"engine", "check", spec} {
		d, _ := os.ReadFile(filepath.Join(dir, n+".qnt"))
		os.WriteFile("/tmp/qb/gen/"+n+".qnt", d, 0o644)
	}
	itf := filepath.Join(dir, "violation.itf.json")
	cmd := exec.Command(quintBin(tb), "run", file, "--backend=rust", "--invariant=alive",
		fmt.Sprintf("--max-steps=%d", len(ops)+len(segs)), "--max-samples=1", "--out-itf="+itf)
	var out bytes.Buffer
	cmd.Stdout, cmd.Stderr = &out, &out
	start := time.Now()
	err := cmd.Run()
	v := Verdict{Ops: len(ops), Elapsed: time.Since(start)}
	switch {
	case err == nil:
		v.Permitted = true
	case strings.Contains(out.String(), "[violation]"):
		v.Detail = diagnose(itf, segs)
	default:
		tb.Fatalf("traceval: quint failed: %v\n%s", err, out.String())
	}
	return v
}

func quintBin(tb testing.TB) string {
	if p, err := exec.LookPath("quint"); err == nil {
		return p
	}
	local, _ := filepath.Abs("../../node_modules/.bin/quint")
	if _, err := os.Stat(local); err == nil {
		return local
	}
	tb.Fatal("traceval: quint not found on PATH or in research/quint/node_modules/.bin")
	return ""
}

// segment is a maximal run of ops between two quiescent cuts: every op of
// earlier segments responded before any op of this one was invoked, so the
// segments linearize one after another and can be searched independently.
type segment struct {
	ops   []op
	preds [][]int // indices local to the segment
}

func segments(ops []op, preds [][]int) []segment {
	var segs []segment
	start, maxRet := 0, int64(-1)
	for i, o := range ops {
		if i > start && o.inv > maxRet {
			segs = append(segs, cut(ops, preds, start, i))
			start = i
		}
		maxRet = max(maxRet, o.ret)
	}
	return append(segs, cut(ops, preds, start, len(ops)))
}

func cut(ops []op, preds [][]int, from, to int) segment {
	s := segment{ops: ops[from:to], preds: make([][]int, to-from)}
	for i := from; i < to; i++ {
		for _, p := range preds[i] {
			if p >= from {
				s.preds[i-from] = append(s.preds[i-from], p-from)
			}
		}
	}
	return s
}

// generate emits a module that advances the set of linearization candidates one
// operation per step, moving to the next quiescent segment when the current
// one is exhausted. The invariant `alive` fails at the first step where no
// candidate can linearize any further operation.
func generate(spec string, segs []segment) string {
	var b strings.Builder
	fmt.Fprintf(&b, "module check {\n  import %s.* from \"./%s\"\n  import engine.* from \"./engine\"\n", spec, spec)
	// Quint's type inference is superlinear in the size of one definition, so
	// every segment is its own small, monomorphic definition.
	b.WriteString("  pure def op(id: int, preds: Set[int], ev: Event): Op[Event] = { id: id, preds: preds, ev: ev }\n")
	names := make([]string, len(segs))
	for si, seg := range segs {
		names[si] = fmt.Sprintf("seg%d", si)
		fmt.Fprintf(&b, "  pure val %s: List[Op[Event]] = [\n", names[si])
		for i, o := range seg.ops {
			ids := make([]string, len(seg.preds[i]))
			for k, p := range seg.preds[i] {
				ids[k] = fmt.Sprint(p)
			}
			fmt.Fprintf(&b, "    op(%d, Set(%s), %s)", i, strings.Join(ids, ", "), o.event)
			if i < len(seg.ops)-1 {
				b.WriteString(",")
			}
			b.WriteString("\n")
		}
		b.WriteString("  ]\n")
	}
	fmt.Fprintf(&b, "  pure val segments: List[List[Op[Event]]] = [%s]\n", strings.Join(names, ", "))
	b.WriteString(`  var cs: Set[Config[State]]
  var seg: int
  var pos: int
  action init = all { cs' = Set({ state: initial, done: Set() }), seg' = 0, pos' = 0 }
  action step =
    if (pos < segments[seg].length()) all {
      cs' = advance(cs, segments[seg], transition),
      seg' = seg,
      pos' = pos + 1,
    } else all {
      seg + 1 < segments.length(),
      cs' = cs.map(c => { state: c.state, done: Set() }),
      seg' = seg + 1,
      pos' = 0,
    }
  val alive = cs != Set()
}
`)
	return b.String()
}

// diagnose reads the last state before the search died and names the
// operations that could not be linearized next.
func diagnose(itfPath string, segs []segment) string {
	raw, err := os.ReadFile(itfPath)
	if err != nil {
		return "no ITF trace produced"
	}
	var doc struct {
		States []struct {
			Seg json.RawMessage `json:"seg"`
			CS  struct {
				Set []struct {
					Done struct {
						Set []json.RawMessage `json:"#set"`
					} `json:"done"`
					State json.RawMessage `json:"state"`
				} `json:"#set"`
			} `json:"cs"`
		} `json:"states"`
	}
	if err := json.Unmarshal(raw, &doc); err != nil || len(doc.States) < 2 {
		return "unreadable ITF trace"
	}
	last := doc.States[len(doc.States)-2]
	if len(last.CS.Set) == 0 {
		return "no surviving configuration"
	}
	seg := segs[itfInt(last.Seg)]
	var b strings.Builder
	fmt.Fprintf(&b, "no valid linearization: stuck inside a concurrent segment of %d operations after linearizing %d; %d candidate histories survive\n",
		len(seg.ops), len(last.CS.Set[0].Done.Set), len(last.CS.Set))
	rejected := map[int]bool{}
	for _, c := range last.CS.Set {
		done := map[int]bool{}
		for _, raw := range c.Done.Set {
			done[itfInt(raw)] = true
		}
		for i := range seg.ops {
			ready := !done[i]
			for _, p := range seg.preds[i] {
				ready = ready && done[p]
			}
			if ready {
				rejected[i] = true
			}
		}
	}
	for i, o := range seg.ops {
		if rejected[i] {
			fmt.Fprintf(&b, "  cannot apply %s (invoked@%d returned@%d)\n", o.event, o.inv, o.ret)
		}
	}
	fmt.Fprintf(&b, "  example surviving state: %s", string(last.CS.Set[0].State))
	return b.String()
}

func itfInt(raw json.RawMessage) int {
	var n int
	if json.Unmarshal(raw, &n) == nil {
		return n
	}
	var big struct {
		Big string `json:"#bigint"`
	}
	_ = json.Unmarshal(raw, &big)
	fmt.Sscan(big.Big, &n)
	return n
}
