package main

import (
	"bytes"
	"context"
	"crypto/sha256"
	_ "embed"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"sync"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/lean"
)

//go:embed Hunt.lean
var dumpSource string

// probe is one call of a model, with the text that its result should have.
type probe struct {
	model      *model
	call       call
	args, want string
}

// leanLibrary compiles what all models share. The result is kept for later runs.
func leanLibrary() (string, error) {
	sum := sha256.Sum256([]byte(core.Support() + dumpSource))
	cache, err := os.UserCacheDir()
	if err != nil {
		return "", err
	}
	dir := filepath.Join(cache, "vergo-hunt", fmt.Sprintf("%x", sum[:8]))
	if _, err := os.Stat(filepath.Join(dir, "Hunt.olean")); err == nil {
		return dir, nil
	}
	if err := os.MkdirAll(filepath.Dir(dir), 0o755); err != nil {
		return "", err
	}
	tmp, err := os.MkdirTemp(filepath.Dir(dir), "new-")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(tmp)
	for name, src := range map[string]string{"Support": core.Support(), "Hunt": dumpSource} {
		if err := os.WriteFile(filepath.Join(tmp, name+".lean"), []byte(src), 0o600); err != nil {
			return "", err
		}
	}
	for _, name := range []string{"Support", "Hunt"} {
		if out, err := runLean(tmp, tmp, "-o", name+".olean", name+".lean"); err != nil {
			return "", fmt.Errorf("compile %s.lean: %w\n%.2000s", name, err, out)
		}
	}
	if err := os.Rename(tmp, dir); err != nil && !os.IsExist(err) {
		if _, e := os.Stat(filepath.Join(dir, "Hunt.olean")); e != nil {
			return "", err
		}
	}
	return dir, nil
}

func runLean(library, dir string, args ...string) ([]byte, error) {
	ctx, cancel := context.WithTimeout(context.Background(), 5*time.Minute)
	defer cancel()
	cmd := exec.CommandContext(ctx, lean.Command(), args...)
	cmd.Dir = dir
	cmd.WaitDelay = time.Second
	cmd.Env = append(os.Environ(), "LEAN_PATH="+library)
	return cmd.CombinedOutput()
}

const fuel = 2000

// leanLiteral writes v as a Lean term of the type in t.
func leanLiteral(v core.Value, t core.RenderValue) string {
	return leanValue(v, t, func(word uint64, t core.RenderValue) string {
		if s, ok := strings.CutPrefix(t.LeanType, "BitVec "); ok {
			return "(" + wordText(word, t) + "#" + s + ")"
		}
		return "(" + wordText(word, t) + ")"
	}, func(xs []string) string {
		if strings.HasPrefix(t.LeanType, "Vector ") {
			return "#v[" + strings.Join(xs, ",") + "]"
		}
		return "[" + strings.Join(xs, ",") + "]"
	})
}

// leanText writes v as the instances of Dump do.
func leanText(v core.Value, t core.RenderValue) string {
	return leanValue(v, t, wordText, func(xs []string) string { return "[" + strings.Join(xs, ",") + "]" })
}

func leanValue(v core.Value, t core.RenderValue, word func(uint64, core.RenderValue) string, list func([]string) string) string {
	var parts []string
	if len(t.Fields) != 0 {
		for i, f := range t.Fields {
			parts = append(parts, leanValue(v.Fields[i], f.Value, word, list))
		}
		return "⟨" + strings.Join(parts, ", ") + "⟩"
	}
	if strings.HasPrefix(t.LeanType, "List ") || strings.HasPrefix(t.LeanType, "Vector ") {
		elem := t.Element
		if elem == nil {
			elem = &core.RenderValue{LeanType: "BitVec 8", Width: 8}
		}
		for _, x := range v.Slice {
			parts = append(parts, word(x, *elem))
		}
		for _, x := range v.Fields {
			parts = append(parts, leanValue(x, *elem, word, list))
		}
		return list(parts)
	}
	return word(v.Word, t)
}

func wordText(w uint64, t core.RenderValue) string {
	if t.LeanType == "Bool" {
		return strconv.FormatBool(w != 0)
	}
	if s, ok := strings.CutPrefix(t.LeanType, "BitVec "); ok {
		if n, err := strconv.Atoi(s); err == nil && n < 64 {
			w &= 1<<n - 1
		}
		return strconv.FormatUint(w, 10)
	}
	if t.Signed || t.LeanType == "Int" && t.GoType != "" && strings.HasPrefix(t.GoType, "int") {
		return strconv.FormatInt(int64(w), 10)
	}
	return strconv.FormatUint(w, 10)
}

// noRecords reports whether Dump can write a result.
func noRecords(t core.RenderValue) bool {
	return len(t.Fields) == 0 && (t.Element == nil || noRecords(*t.Element))
}

var (
	proofDeclaration = regexp.MustCompile(`^(@\[[^\]]*\] )?(private )?(theorem |def (program|code|start|edge|drive|interpreted|interpretInvocation|interpretRec|Agreement)\b|deriving instance )`)
	derivedStep      = regexp.MustCompile(`(?m)^(inductive Step where\n(?:  \|.*\n)*)  deriving DecidableEq, Repr$`)
)

// withoutProofs drops the second definition of each function and the proofs that
// it agrees with the first, which take most of the time. vergo verify checks them.
func withoutProofs(model string) string {
	model = derivedStep.ReplaceAllString(model, "$1")
	var out []string
	skip := false
	for line := range strings.SplitSeq(model, "\n") {
		if line != "" && !strings.ContainsAny(line[:1], " \t|)}") && !strings.HasPrefix(line, "termination_by") && !strings.HasPrefix(line, "decreasing_by") {
			if skip = proofDeclaration.MatchString(line); skip {
				for len(out) != 0 && (strings.HasPrefix(out[len(out)-1], "set_option ") && strings.HasSuffix(out[len(out)-1], " in") || strings.HasPrefix(out[len(out)-1], "@[")) {
					out = out[:len(out)-1]
				}
			}
		}
		if !skip {
			out = append(out, line)
		}
	}
	return strings.Join(out, "\n")
}

// checkLean runs each probe and records what the model returned instead of the
// expected result, or why there is none.
func checkLean(library, dir string, batches int, probes []probe) error {
	var models []*model
	grouped := map[*model][]probe{}
	for _, p := range probes {
		if grouped[p.model] == nil {
			models = append(models, p.model)
		}
		grouped[p.model] = append(grouped[p.model], p)
	}
	groups := make([][]*model, min(len(models), batches*4))
	for i, m := range models {
		groups[i%len(groups)] = append(groups[i%len(groups)], m)
	}
	errs := make([]error, len(groups))
	var wg sync.WaitGroup
	limit := make(chan bool, batches)
	for i, ms := range groups {
		wg.Go(func() {
			limit <- true
			defer func() { <-limit }()
			errs[i] = leanBatch(library, dir, fmt.Sprintf("Batch%d-%s", i, os.Getenv("GOARCH")), ms, grouped)
		})
	}
	wg.Wait()
	for _, err := range errs {
		if err != nil {
			return err
		}
	}
	return nil
}

func leanBatch(library, dir, name string, ms []*model, probes map[*model][]probe) error {
	var b strings.Builder
	b.WriteString("import Hunt\nset_option linter.all false\nset_option maxRecDepth 100000\n")
	ends := make([]int, len(ms)) // the last line of each model
	for i, m := range ms {
		ns := fmt.Sprintf("M%d", i)
		body := strings.ReplaceAll(withoutProofs(m.lean), "_root_.", "_root_."+ns+".")
		fmt.Fprintf(&b, "namespace %s\n%s\n", ns, body)
		b.WriteString("def huntRun : IO Unit := do\n")
		for j, p := range probes[m] {
			fmt.Fprintf(&b, "  IO.println (\"@%d %d \" ++ %s)\n", i, j, m.observe(p.args))
		}
		fmt.Fprintf(&b, "#eval huntRun\nend %s\n", ns)
		ends[i] = strings.Count(b.String(), "\n")
	}
	if err := os.WriteFile(filepath.Join(dir, name+".lean"), []byte(b.String()), 0o600); err != nil {
		return err
	}
	out, _ := runLean(library, dir, name+".lean")
	seen := map[[2]int]bool{}
	for line := range bytes.SplitSeq(out, []byte("\n")) {
		text := string(line)
		if at := strings.Index(text, "@"); at >= 0 {
			var i, j int
			if n, _ := fmt.Sscanf(text[at:], "@%d %d ", &i, &j); n == 2 && i < len(ms) && j < len(probes[ms[i]]) {
				got := strings.SplitN(text[at:], " ", 3)[2]
				if ms[i].route == "rule" && ms[i].program.Writable {
					got, _, _ = strings.Cut(got, " ") // The list that the rule changed follows its result.
				}
				seen[[2]int{i, j}] = true
				ms[i].observed(probes[ms[i]][j], "lean", got)
				continue
			}
		}
		if rest, ok := strings.CutPrefix(text, name+".lean:"); ok && strings.Contains(text, " error: ") {
			n, _ := strconv.Atoi(strings.SplitN(rest, ":", 2)[0])
			if i, _ := slices.BinarySearch(ends, n); i < len(ms) && ms[i].leanError == "" {
				ms[i].leanError = rest
			}
		}
	}
	for i, m := range ms {
		for j := range probes[m] {
			if !seen[[2]int{i, j}] && m.leanError == "" {
				m.leanError = fmt.Sprintf("no output: %.300s", out)
			}
		}
	}
	return nil
}

// observe is a Lean term for the text of what the model does with these inputs.
func (m *model) observe(args string) string {
	call := "implementation" + args
	switch m.abi.Adapter {
	case "direct":
		return "Dump.dump (" + call + ")"
	case "panic-outcome":
		return "(match " + call + " with | .done r => Dump.dump r | .panic => \"panic\")"
	case "checked-option":
		return "(match " + call + " with | some r => Dump.dump r | none => \"panic\")"
	case "fuel-step":
		var names, dumps []string
		for i := range m.abi.Results {
			names = append(names, fmt.Sprintf("r%d", i))
			dumps = append(dumps, fmt.Sprintf("Dump.dump r%d", i))
		}
		return "(match " + call + " with | .done " + strings.Join(names, " ") + " => " + strings.Join(dumps, " ++ \" \" ++ ") + " | .panic => \"panic\" | .exhausted => \"exhausted\" | _ => \"invalid\")"
	}
	return ""
}
