// Package try searches for inputs that break Go rules. It compiles the rules
// with the package under test and calls them natively, so it needs neither
// Lean nor a model of the code.
package try

import (
	"bufio"
	"bytes"
	"cmp"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/json"
	"errors"
	"fmt"
	"go/format"
	"maps"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"text/template"
	"time"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed driver.go.tmpl
var driverSource string

var driverTemplate = template.Must(template.New("driver").Parse(driverSource))

// callLimit bounds one call to a rule before it is reported as not finishing.
const callLimit = 5 * time.Second

type Options struct {
	Tries  int
	Seed   uint64
	Budget time.Duration // search time per rule
}

// Statuses of a tried rule. Passed means only that no failure was found, and
// BarelyTested that almost no input got far enough to find one, see Barely.
const (
	Passed       = "passed"
	BarelyTested = "barely_tested"
	Broken       = "broken"
	Unsupported  = "unsupported"
	Crashed      = "crashed"
)

// enoughInputs is how many inputs must get past the early returns of a rule
// for it to count as tested, unless they are most of those that were tried.
const enoughInputs = 100

// Barely reports whether so few of the tried inputs got past the early returns
// of a rule that finding no failure says little.
func Barely(tried, early int) bool {
	rest := tried - early
	return early != 0 && rest < enoughInputs && rest <= tried/10
}

type Result struct {
	Package  string        `json:"package"`
	Name     string        `json:"name"`
	Location core.Location `json:"location"`
	Status   string        `json:"status"`
	Message  string        `json:"message,omitempty"`
	Tried    int           `json:"tried"`
	// Early counts the tried inputs that ended at a return true before the end
	// of the rule, and EarlyAt is where most of them did.
	Early   int            `json:"early_returns,omitempty"`
	EarlyAt *core.Location `json:"early_return_at,omitempty"`
	// Zeroed names struct fields of a type that cannot be made. Every input
	// had their zero value.
	Zeroed  []string `json:"zeroed,omitempty"`
	Failure *Failure `json:"failure,omitempty"`
	Saved   string   `json:"saved,omitempty"`
}

type Failure struct {
	Inputs []Input `json:"inputs"`
	// Panic describes how the rule ended when it did not return.
	Panic string `json:"panic,omitempty"`
	Hung  bool   `json:"hung,omitempty"`
	// Unrepeatable reports that calling the rule again gave another answer.
	Unrepeatable bool `json:"unrepeatable,omitempty"`
	// Outside reports that an input is code that vergo try made up, which the
	// values describe in words.
	Outside bool `json:"outside,omitempty"`
	// Waits reports that the code sleeps or waits for a timer. The rule ran with
	// a clock that skips such times.
	Waits bool `json:"waits,omitempty"`
	// NotSaved says why Save cannot write a Go test for the failure.
	NotSaved string            `json:"not_saved,omitempty"`
	source   []string          // the inputs as Go if Outside is set
	decls    string            // the types that source needs
	imports  map[string]string // import path to package name
	clock    bool              // an input is a time relative to the current one
	pkg      string
}

type Input struct {
	Name  string `json:"name"`
	Value string `json:"value"` // Go source
	// Same names the earlier input that holds the same pointer.
	Same string `json:"same,omitempty"`
}

// Run tries the given valid rules, which must share one package path.
func Run(ctx context.Context, root string, rules []core.Rule, constants *core.Constants, opts Options) ([]Result, error) {
	tmp, err := os.MkdirTemp("", "vergo-try-*")
	if err != nil {
		return nil, err
	}
	defer os.RemoveAll(tmp)
	exe, err := build(ctx, root, tmp, rules)
	if err != nil {
		return nil, err
	}
	results := make([]Result, len(rules))
	for i, r := range rules {
		results[i] = Result{Package: r.Package, Name: r.Name, Location: r.Location}
	}
	near := map[string]core.Constants{}
	for _, r := range rules {
		near[r.Name] = r.Near
	}
	config := map[string]any{
		"Package": rules[0].Package, "Tries": opts.Tries, "Seed": opts.Seed, "Budget": opts.Budget, "CallLimit": callLimit,
		"Constants": constants, "Near": near, "Out": filepath.Join(tmp, "results.json"),
	}
	run := func(first int, small bool) (last int, message string, err error) {
		config["First"], config["Small"] = first, small
		n := len(rules) - first
		if small {
			n = 1
		}
		data, err := json.Marshal(config)
		if err != nil {
			return 0, "", err
		}
		if err := os.WriteFile(filepath.Join(tmp, "config.json"), data, 0600); err != nil {
			return 0, "", err
		}
		// Searching and simplifying each get the budget once. The search can start
		// again once, for code that waits.
		ctx, cancel := context.WithTimeout(ctx, time.Duration(n)*(3*opts.Budget+2*callLimit)+time.Minute)
		defer cancel()
		cmd := exec.CommandContext(ctx, exe)
		cmd.Dir = filepath.Join(root, filepath.Dir(filepath.FromSlash(rules[0].Location.File)))
		// An old go.mod can select timers that do not work with testing/synctest.
		debug := strings.TrimPrefix(os.Getenv("GODEBUG")+",asynctimerchan=0", ",")
		cmd.Env = append(os.Environ(), "VERGO_TRY_CONFIG="+filepath.Join(tmp, "config.json"), "GODEBUG="+debug)
		cmd.WaitDelay = time.Second
		var stderr bytes.Buffer
		cmd.Stderr = &stderr
		runErr := cmd.Run()
		if ctx.Err() != nil {
			return 0, "", fmt.Errorf("rules in %s did not finish: %w", rules[0].Package, ctx.Err())
		}
		last, err = read(filepath.Join(tmp, "results.json"), rules, results)
		if err == nil && last < first {
			err = errors.New("the rules did not start")
		}
		if err != nil {
			return 0, "", errors.Join(err, runErr)
		}
		return last, firstLine(stderr.String(), runErr), nil
	}
	// A rule can end the process, for example when it uses up the memory. The
	// rules after it then run in a new one.
	for first := 0; first < len(rules); {
		last, message, err := run(first, false)
		if err != nil {
			return nil, err
		}
		first = last + 1
		r := &results[last]
		if r.Status != "" {
			continue
		}
		if outOfMemory(message) {
			// Large numbers are often the reason, as in make([]int, n).
			if _, _, err := run(last, true); err != nil {
				return nil, err
			}
			if r.Status == Passed {
				r.Message = fmt.Sprintf("Only numbers from -%d to %[1]d were tried, because the rule runs out of memory with larger ones.", smallNumber)
			}
		}
		if r.Status == "" {
			r.Status, r.Message = Crashed, "the rule ended the process: "+message
		}
	}
	for i := range results {
		if r := &results[i]; r.Status == Passed && Barely(r.Tried, r.Early) {
			r.Status = BarelyTested
		}
	}
	return results, nil
}

// smallNumber is the largest number that a rule gets after it ran out of memory.
const smallNumber = 4096

func outOfMemory(message string) bool {
	return strings.Contains(message, "out of memory") || strings.Contains(message, "goroutine stack exceeds")
}

func firstLine(s string, err error) string {
	for line := range strings.Lines(s) {
		if line = strings.TrimSpace(line); line != "" {
			return line
		}
	}
	return fmt.Sprint(err)
}

// read fills results and returns the index of the last rule that started.
func read(path string, rules []core.Rule, results []Result) (int, error) {
	f, err := os.Open(path)
	if err != nil {
		return 0, fmt.Errorf("the rules did not start: %w", err)
	}
	defer f.Close()
	last := -1
	dec := json.NewDecoder(bufio.NewReader(f))
	for dec.More() {
		var row struct {
			Name, Status, Message, Panic string
			Tried                        int
			Early                        []int
			Inputs, Zeroed               []string
			Imports                      map[string]string
			Unrepeatable, Hung, Waits    bool
			Clock, Outside               bool
			Same                         []int
			Source                       []string
			Decls, NotSaved              string
		}
		if err := dec.Decode(&row); err != nil {
			return 0, err
		}
		i := slices.IndexFunc(rules, func(r core.Rule) bool { return r.Name == row.Name })
		if i < 0 {
			return 0, fmt.Errorf("unexpected rule %q", row.Name)
		}
		if row.Status == "running" {
			last = i
			continue
		}
		r := &results[i]
		r.Status, r.Message, r.Tried, r.Zeroed = row.Status, row.Message, row.Tried, row.Zeroed
		most := 0
		for site, n := range row.Early {
			r.Early += n
			if n > most {
				most, r.EarlyAt = n, &rules[i].EarlyReturns[site].Location
			}
		}
		if row.Status == Broken {
			r.Failure = &Failure{Panic: row.Panic, Hung: row.Hung, Unrepeatable: row.Unrepeatable, Outside: row.Outside, Waits: row.Waits, clock: row.Clock, imports: row.Imports, pkg: rules[i].PackageName, source: row.Source, decls: row.Decls}
			r.Failure.NotSaved = r.Failure.notSaved(row.NotSaved)
			for j, value := range row.Inputs {
				in := Input{Name: rules[i].Inputs[j], Value: value}
				if j < len(row.Same) && row.Same[j] > 0 {
					if name := rules[i].Inputs[row.Same[j]-1]; name != "_" {
						in.Same = name
					}
				}
				r.Failure.Inputs = append(r.Failure.Inputs, in)
			}
		}
	}
	return last, nil
}

func build(ctx context.Context, root, tmp string, rules []core.Rule) (string, error) {
	var src bytes.Buffer
	if err := driverTemplate.Execute(&src, map[string]any{"PackageName": rules[0].PackageName, "Rules": rules, "Held": rules[0].Held, "SmallNumber": smallNumber}); err != nil {
		return "", err
	}
	file := filepath.Join(tmp, "driver.go")
	if err := os.WriteFile(file, src.Bytes(), 0600); err != nil {
		return "", err
	}
	dir := filepath.Join(root, filepath.Dir(filepath.FromSlash(rules[0].Location.File)))
	replace, err := markEarlyReturns(root, tmp, rules)
	if err != nil {
		return "", err
	}
	replace[filepath.Join(dir, "zz_vergo_try_test.go")] = file
	overlay, err := json.Marshal(map[string]any{"Replace": replace})
	if err != nil {
		return "", err
	}
	overlayFile := filepath.Join(tmp, "overlay.json")
	if err := os.WriteFile(overlayFile, overlay, 0600); err != nil {
		return "", err
	}
	exe := filepath.Join(tmp, "rules.test.exe")
	cmd := exec.CommandContext(ctx, "go", "test", "-c", "-vet=off", "-overlay", overlayFile, "-o", exe, rules[0].Tested)
	cmd.Dir = root
	if out, err := cmd.CombinedOutput(); err != nil {
		return "", fmt.Errorf("build the tests of %s: %w\n%.2000s", rules[0].Tested, err, out)
	}
	return exe, nil
}

// markEarlyReturns copies the files of the rules so that every early return
// true reports itself to the driver. It returns the copies by original path.
func markEarlyReturns(root, tmp string, rules []core.Rule) (map[string]string, error) {
	type edit struct {
		offset int
		text   string
	}
	edits := map[string][]edit{}
	for _, r := range rules {
		for site, early := range r.EarlyReturns {
			edits[r.Location.File] = append(edits[r.Location.File], edit{early.Offset, fmt.Sprintf("vergoEarly(%d)", site)})
		}
	}
	replace := map[string]string{}
	for name, list := range edits {
		path := filepath.Join(root, filepath.FromSlash(name))
		src, err := os.ReadFile(path)
		if err != nil {
			return nil, err
		}
		slices.SortFunc(list, func(a, b edit) int { return cmp.Compare(b.offset, a.offset) })
		for _, e := range list {
			end := e.offset + len("true")
			if end > len(src) || string(src[e.offset:end]) != "true" {
				return nil, fmt.Errorf("%s changed while vergo try was reading it", name)
			}
			src = slices.Replace(src, e.offset, end, []byte(e.text)...)
		}
		marked := filepath.Join(tmp, fmt.Sprintf("rules%d.go", len(replace)))
		if err := os.WriteFile(marked, src, 0600); err != nil {
			return nil, err
		}
		replace[path] = marked
	}
	return replace, nil
}

// Call writes the failing call with input names, for people to read.
func (r Result) Call() string {
	parts := make([]string, len(r.Failure.Inputs))
	for i, in := range r.Failure.Inputs {
		parts[i] = in.Name + "=" + cmp.Or(in.Same, in.Value)
	}
	return r.Name + "(" + strings.Join(parts, ", ") + ")"
}

// stuck describes a call that waits forever. It is what the driver says.
const stuck = "waits for something that never happens"

// notSaved says why no Go test can repeat the failure, or nothing if one can.
func (f *Failure) notSaved(why string) string {
	switch {
	case f.Unrepeatable:
		return "a second call with this input did not fail"
	case why != "":
		return why
	case f.Hung && f.Waits && f.Panic != stuck:
		return "the code waits and also never ends, and a test cannot stop such code"
	case f.Waits && strings.Contains(f.decls, nowCall):
		return "the code waits, and the code that Vergo made up returns the current time"
	}
	return ""
}

const nowCall = "time.Now()"

// arguments writes the failing inputs as Go arguments. A pointer that appears
// twice needs a variable, which declare introduces.
func (r *Result) arguments() (declare, args string) {
	inputs := r.Failure.Inputs
	values := make([]string, len(inputs))
	source := r.Name + " t"
	for i, in := range inputs {
		values[i] = in.Value
		if r.Failure.source != nil {
			values[i] = r.Failure.source[i]
		}
		source += " " + values[i]
	}
	for i, in := range inputs {
		if in.Same == "" {
			continue
		}
		first := slices.IndexFunc(inputs, func(x Input) bool { return x.Name == in.Same })
		name := in.Same
		if regexp.MustCompile(`\b` + regexp.QuoteMeta(name) + `\b`).MatchString(source) {
			name += "Input" // The parameter's name would hide something the test uses.
		}
		if values[first] != name {
			declare += name + " := " + values[first] + "\n"
			values[first] = name
		}
		values[i] = name
	}
	args = strings.Join(values, ", ")
	if r.Failure.clock && !strings.Contains(r.Failure.decls, nowCall) {
		// Two calls of time.Now would change the time between the inputs.
		name := "start"
		for regexp.MustCompile(`\b` + name + `\b`).MatchString(source + declare) {
			name += "Time"
		}
		declare = name + " := " + nowCall + "\n" + strings.ReplaceAll(declare, nowCall, name)
		args = strings.ReplaceAll(args, nowCall, name)
	}
	return declare, args
}

// fakeID stands for the name of the test in the names of made-up types.
const fakeID = "vergoID"

// test writes the failure as a Go test. It also returns the hash that is part
// of its names.
func (r *Result) test() (source, id string) {
	f := r.Failure
	declare, args := r.arguments()
	call := r.Name + "(" + args + ")"
	id = fmt.Sprintf("%x", sha256.Sum256([]byte(f.decls+declare+call)))[:8]
	imports := maps.Clone(f.imports)
	if imports == nil {
		imports = map[string]string{}
	}
	// use returns the name of a package that the test itself needs.
	use := func(path, name string) string {
		if imports[path] == "" {
			free := name
			for i := 2; slices.Contains(slices.Collect(maps.Values(imports)), free); i++ {
				free = fmt.Sprint(name, i)
			}
			imports[path] = free
		}
		return imports[path]
	}
	decls := f.decls
	if strings.Contains(decls, nowCall) {
		// All times are relative to one, also those in the made-up types.
		start := "start_" + fakeID
		decls = "var " + start + " = " + nowCall + "\n\n" + strings.ReplaceAll(decls, nowCall, start)
		declare, call = strings.ReplaceAll(declare, nowCall, start), strings.ReplaceAll(call, nowCall, start)
	}
	falseText := fmt.Sprintf("t.Error(%q)", r.Name+" is false for this input")
	var body string
	switch {
	case f.Waits:
		// The clock of a bubble moves on when all of its goroutines wait. One that
		// waits forever fails the test.
		// A go.mod before Go 1.23 selects old timers, which a bubble refuses.
		environment := use("os", "os")
		body = fmt.Sprintf("t.Setenv(\"GODEBUG\", %s.Getenv(\"GODEBUG\")+\",asynctimerchan=0\") // synctest needs the timers of Go 1.23\n", environment)
		body += fmt.Sprintf("// The clock in here skips the times when the code waits.\n%s.Test(t, func(t *testing.T) {\n%sif !%s {\n%s\n}\n})\n", use("testing/synctest", "synctest"), declare, call, falseText)
	case f.Hung:
		clock := use("time", "time")
		body = fmt.Sprintf("%sdone := make(chan bool, 1)\ngo func() { done <- %s }()\nselect {\ncase ok := <-done:\nif !ok {\n%s\n}\ncase <-%s.After(%d * %s.Second):\nt.Fatal(%q)\n}\n",
			declare, call, falseText, clock, callLimit/time.Second, clock, r.Name+" does not finish for this input")
	default:
		body = fmt.Sprintf("%sif !%s {\n%s\n}\n", declare, call, falseText)
	}
	var b strings.Builder
	if f.Waits {
		b.WriteString("//go:build go1.25\n\n")
	}
	fmt.Fprintf(&b, "package %s\n\nimport (\n\"testing\"\n", f.pkg)
	for _, path := range slices.Sorted(maps.Keys(imports)) {
		fmt.Fprintf(&b, "%s %q\n", imports[path], path)
	}
	fmt.Fprintf(&b, ")\n\n// Found by vergo try.\nfunc Test%s_%s(t *testing.T) {\n%s}\n", r.Name, id, body)
	if decls != "" {
		b.WriteString("\n" + decls)
	}
	return strings.ReplaceAll(b.String(), fakeID, id), id
}

// Save writes the failure as an ordinary Go test next to the rule and returns
// its path relative to root. Saving the same failure again is not an error.
func (r *Result) Save(root string) error {
	if why := r.Failure.NotSaved; why != "" {
		return fmt.Errorf("no test for %s: %s", r.Name, why)
	}
	source, id := r.test()
	src, err := format.Source([]byte(source))
	if err != nil {
		return fmt.Errorf("write a test for %s: %w", r.Name, err)
	}
	name := filepath.Join(filepath.Dir(filepath.FromSlash(r.Location.File)), strings.ToLower(r.Name)+"_"+id+"_test.go")
	path := filepath.Join(root, name)
	f, err := os.OpenFile(path, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0644)
	if errors.Is(err, os.ErrExist) {
		if old, e := os.ReadFile(path); e == nil && bytes.Equal(old, src) {
			r.Saved = filepath.ToSlash(name)
			return nil
		}
	}
	if err != nil {
		return err
	}
	_, err = f.Write(src)
	if err = errors.Join(err, f.Close()); err != nil {
		return err
	}
	if r.Failure.decls != "" {
		// The types that Vergo wrote for this test are more than a call with values.
		// A file that does not compile would stop all tests of the package.
		if err := compiles(filepath.Dir(path)); err != nil {
			r.Failure.NotSaved = "the test does not compile, which is a mistake in Vergo: " + err.Error()
			return os.Remove(path)
		}
	}
	r.Saved = filepath.ToSlash(name)
	return nil
}

// compiles builds the tests of the package in dir without running them.
func compiles(dir string) error {
	tmp, err := os.MkdirTemp("", "vergo-save-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(tmp)
	cmd := exec.Command("go", "test", "-c", "-vet=off", "-o", filepath.Join(tmp, "saved.test.exe"), ".")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("%w\n%.1000s", err, out)
	}
	return nil
}
