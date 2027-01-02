package main

import (
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"strconv"
	"strings"
)

var staleSchedule = []string{
	"acquire:a", "deliver:1", "deliver:2", "write:a", "tick", "tick",
	"acquire:b", "deliver:4", "deliver:5", "write:b", "deliver:6", "deliver:3",
}

func (g *gen) recordMessages() error {
	origITF, origSteps, err := g.scriptedTrace(false)
	if err != nil {
		return err
	}
	bugITF, bugSteps, err := g.scriptedTrace(true)
	if err != nil {
		return err
	}
	first := firstDiff(origSteps, bugSteps)
	if first < 0 {
		return fmt.Errorf("buggy-resource model trace did not differ from the original")
	}

	if err := writeFile(filepath.Join(g.out, "stale-original.itf.json"), origITF); err != nil {
		return err
	}
	origReplay, err := g.replay(g.root, "TestFencedMBT", filepath.Join(g.out, "stale-original.itf.json"))
	if err != nil {
		return err
	}
	if origReplay.Exit != 0 {
		return fmt.Errorf("original Go replay failed:\n%s\n%s", origReplay.Stdout, origReplay.Stderr)
	}

	buggyRoot, err := os.MkdirTemp("", "tour-buggy-go-")
	if err != nil {
		return err
	}
	defer os.RemoveAll(buggyRoot)
	if err := gitArchive(g.root, g.commit, buggyRoot); err != nil {
		return err
	}
	kernelPath := filepath.Join(buggyRoot, "examples/distributed/fenced/kernel/kernel.go")
	kernel, err := os.ReadFile(kernelPath)
	if err != nil {
		return err
	}
	if err := mustOnce(string(kernel), "return token > 0 && token >= high", "Go Accept body"); err != nil {
		return err
	}
	mut := strings.Replace(string(kernel), "return token > 0 && token >= high", "return true", 1)
	if err := os.WriteFile(kernelPath, []byte(mut), 0o644); err != nil {
		return err
	}
	origPath := filepath.Join(g.out, "stale-original.itf.json")
	if err := writeFile(origPath, origITF); err != nil {
		return err
	}
	buggyReplay, err := g.replay(buggyRoot, "TestFencedMBT", origPath)
	if err != nil {
		return err
	}
	if buggyReplay.Exit == 0 {
		return fmt.Errorf("buggy-resource Go replay matched the original model; expected a difference")
	}
	goSteps, err := parseGoMismatch(origSteps, buggyReplay.Stdout+"\n"+buggyReplay.Stderr)
	if err != nil {
		return err
	}

	recITF, err := gitShow(g.root, g.commit, "examples/distributed/fenced/verify/recovery/lost-sync.itf.json")
	if err != nil {
		return err
	}
	recPath := filepath.Join(g.out, "lost-sync.itf.json")
	if err := writeFile(recPath, recITF); err != nil {
		return err
	}
	recReplay, err := g.replay(g.root, "TestResourceRecoveryMBT", recPath)
	if err != nil {
		return err
	}
	if recReplay.Exit != 0 {
		return fmt.Errorf("recovery replay failed:\n%s\n%s", recReplay.Stdout, recReplay.Stderr)
	}
	recSteps, err := parseITF(recITF, nil)
	if err != nil {
		return err
	}

	if err := writeFile(filepath.Join(g.out, "stale-original.itf.json"), origITF); err != nil {
		return err
	}
	if err := writeFile(filepath.Join(g.out, "stale-buggy-model.itf.json"), bugITF); err != nil {
		return err
	}

	g.bundle.Messages = Messages{
		Schedule: staleSchedule,
		Original: TraceView{Label: "original resource", Kind: "model+go", Steps: origSteps, ITF: string(origITF), Replay: origReplay, ModelOnly: false},
		BuggyModel: TraceView{Label: "resource accepts every write", Kind: "model", Steps: bugSteps, ITF: string(bugITF), FirstDiff: first, ModelOnly: true},
		BuggyGo: TraceView{Label: "Go Accept returns true for every token", Kind: "go", Steps: goSteps, Replay: buggyReplay, FirstDiff: first, ModelOnly: false},
		Recovery: TraceView{Label: "resource restart after a lost sync", Kind: "model+go", Steps: recSteps, ITF: string(recITF), Replay: recReplay},
		FirstDiff: first,
	}
	return nil
}

func parseGoMismatch(orig []Step, text string) ([]Step, error) {
	if !strings.Contains(text, "they differ here") {
		return nil, fmt.Errorf("buggy-resource Go replay did not report a step difference:\n%s", text)
	}
	out := append([]Step(nil), orig...)
	if len(out) == 0 {
		return nil, fmt.Errorf("empty original steps")
	}
	last := out[len(out)-1]
	high, writes, rejected := last.High, last.Writes, last.Rejected
	for _, line := range strings.Split(text, "\n") {
		fields := strings.Fields(line)
		if len(fields) >= 5 && fields[1] == "model" && fields[3] == "code" {
			n, err := strconv.Atoi(fields[4])
			if err != nil {
				continue
			}
			switch fields[0] {
			case "high":
				high = n
			case "writes":
				writes = n
			case "rejected":
				rejected = n
			}
		}
	}
	if high == last.High && writes == last.Writes && rejected == last.Rejected {
		return nil, fmt.Errorf("could not read Go resource values from replay output:\n%s", text)
	}
	last.High, last.Writes, last.Rejected = high, writes, rejected
	last.Note = "Recorded from vergo replay of the original schedule against a temporary copy whose Accept returns true."
	out[len(out)-1] = last
	return out, nil
}

func (g *gen) replay(dir, test, itfPath string) (Run, error) {
	stdout, stderr, exit, err := runCmd(dir, []string{"GOWORK="}, g.vergo, "replay", "-target", "fenced-conformance", "-test", test, itfPath)
	if err != nil {
		return Run{}, err
	}
	return Run{
		Command:  "vergo replay -target fenced-conformance -test " + test + " TRACE",
		Platform: g.platform, Exit: exit, Stdout: stdout, Stderr: stderr,
	}, nil
}

func (g *gen) scriptedTrace(buggy bool) ([]byte, []Step, error) {
	dir, err := os.MkdirTemp("", "tour-quint-")
	if err != nil {
		return nil, nil, err
	}
	defer os.RemoveAll(dir)
	src, err := gitShow(g.root, g.commit, "examples/distributed/fenced/verify/fenced.qnt")
	if err != nil {
		return nil, nil, err
	}
	model, err := scriptModel(string(src), staleSchedule)
	if err != nil {
		return nil, nil, err
	}
	if buggy {
		if err := mustOnce(model, "lease::accepts(high, msg.token)", "model accepts site"); err != nil {
			return nil, nil, err
		}
		model = strings.Replace(model, "lease::accepts(high, msg.token)", "true", 1)
	}
	model = strings.ReplaceAll(model, "../../../../specs/", "./")
	if err := os.WriteFile(filepath.Join(dir, "fenced.qnt"), []byte(model), 0o644); err != nil {
		return nil, nil, err
	}
	for _, name := range []string{"network.qnt", "fencing.qnt"} {
		b, err := gitShow(g.root, g.commit, "specs/"+name)
		if err != nil {
			return nil, nil, err
		}
		if err := os.WriteFile(filepath.Join(dir, name), b, 0o644); err != nil {
			return nil, nil, err
		}
	}
	itf := filepath.Join(dir, "trace.itf.json")
	_, stderr, exit, err := runCmd(dir, nil, "quint", "run", "--backend=rust", "--mbt", "--main=fenced",
		"--seed=42", "--max-steps="+strconv.Itoa(len(staleSchedule)), "--max-samples=1",
		"--invariant=safe", "--out-itf="+itf, "--verbosity=1", "fenced.qnt")
	if err != nil {
		return nil, nil, err
	}
	if !buggy && exit != 0 {
		return nil, nil, fmt.Errorf("original scripted quint run failed: %s", stderr)
	}
	if buggy && exit == 0 {
		return nil, nil, fmt.Errorf("buggy scripted quint run did not refute safe")
	}
	raw, err := os.ReadFile(itf)
	if err != nil {
		return nil, nil, err
	}
	named, err := renameActions(raw, staleSchedule)
	if err != nil {
		return nil, nil, err
	}
	steps, err := parseITF(named, staleSchedule)
	if err != nil {
		return nil, nil, err
	}
	return named, steps, nil
}

func scriptModel(src string, steps []string) (string, error) {
	var dispatch, clients, ids []string
	for i, step := range steps {
		action, pick, _ := strings.Cut(step, ":")
		if i == len(steps)-1 {
			dispatch = append(dispatch, action)
		} else {
			dispatch = append(dispatch, fmt.Sprintf("if (cursor == %d) %s else ", i, action))
		}
		id := "0"
		if action == "deliver" || action == "duplicate" {
			id = pick
		}
		ids = append(ids, id)
		clients = append(clients, fmt.Sprintf("%q", pick))
	}
	setup := fmt.Sprintf("var cursor: int\n  val clientPick = [%s].nth(cursor)\n  val packetPick = [%s].nth(cursor)\n  action init = all { cursor' = 0,",
		strings.Join(clients, ","), strings.Join(ids, ","))
	if strings.Count(src, "action init = all {") != 1 {
		return "", fmt.Errorf("fenced.qnt init anchor missing or repeated")
	}
	s := strings.Replace(src, "action init = all {", setup, 1)
	for _, set := range []string{"clients", "holders"} {
		s = strings.ReplaceAll(s, set+".oneOf()", set+".filter(c => c == clientPick).oneOf()")
	}
	for _, set := range []string{"net::ids(packets)", "net::ids(ready)"} {
		s = strings.ReplaceAll(s, set+".oneOf()", set+".filter(n => n == packetPick).oneOf()")
	}
	before, rest, ok := strings.Cut(s, "action step =")
	_, after, found := strings.Cut(rest, "val safe =")
	if !ok || !found {
		return "", fmt.Errorf("missing model dispatcher or invariant")
	}
	witness := "high == 2 and rejected == 1 and writes == 1 and staleRejected and not(equalAccepted)"
	return fmt.Sprintf("%saction step = all {\n    cursor' = cursor + 1,\n    %s\n  }\n  observation witness = cursor == %d and (%s)\n  val safe =%s",
		before, strings.Join(dispatch, ""), len(steps), witness, after), nil
}

func renameActions(raw []byte, schedule []string) ([]byte, error) {
	var trace map[string]any
	if err := json.Unmarshal(raw, &trace); err != nil {
		return nil, err
	}
	states, _ := trace["states"].([]any)
	if len(states) != len(schedule)+1 {
		return nil, fmt.Errorf("trace has %d states, want %d", len(states), len(schedule)+1)
	}
	for i, st := range states {
		m := st.(map[string]any)
		if i == 0 {
			m["mbt::actionTaken"] = "init"
		} else {
			action, _, _ := strings.Cut(schedule[i-1], ":")
			m["mbt::actionTaken"] = action
		}
		delete(m, "cursor")
	}
	if vars, ok := trace["vars"].([]any); ok {
		var keep []any
		for _, v := range vars {
			if v != "cursor" {
				keep = append(keep, v)
			}
		}
		trace["vars"] = keep
	}
	return json.Marshal(trace)
}

func parseITF(raw []byte, schedule []string) ([]Step, error) {
	var trace struct {
		States []map[string]any `json:"states"`
	}
	if err := json.Unmarshal(raw, &trace); err != nil {
		return nil, err
	}
	var steps []Step
	for i, st := range trace.States {
		action, _ := st["mbt::actionTaken"].(string)
		pick := pickOf(st["mbt::nondetPicks"])
		if i > 0 && schedule != nil && i-1 < len(schedule) {
			_, p, _ := strings.Cut(schedule[i-1], ":")
			if p != "" {
				pick = p
			}
		}
		steps = append(steps, Step{
			Index: i, Action: action, Pick: pick,
			High: itfInt(st["high"]), Writes: itfInt(st["writes"]), Rejected: itfInt(st["rejected"]),
			Epoch: itfInt(st["epoch"]), A: itfInt(st["a"]), B: itfInt(st["b"]), Now: itfInt(st["now"]),
		})
	}
	return steps, nil
}

func pickOf(v any) string {
	m, _ := v.(map[string]any)
	if m == nil {
		return ""
	}
	if who, ok := m["who"].(map[string]any); ok && who["tag"] == "Some" {
		if s, ok := who["value"].(string); ok {
			return s
		}
	}
	if id, ok := m["id"].(map[string]any); ok && id["tag"] == "Some" {
		return fmt.Sprint(itfInt(id["value"]))
	}
	return ""
}

func itfInt(v any) int {
	switch x := v.(type) {
	case map[string]any:
		if s, ok := x["#bigint"].(string); ok {
			n, _ := strconv.Atoi(s)
			return n
		}
	case float64:
		return int(x)
	case json.Number:
		n, _ := x.Int64()
		return int(n)
	}
	return 0
}

func firstDiff(a, b []Step) int {
	n := len(a)
	if len(b) < n {
		n = len(b)
	}
	for i := 0; i < n; i++ {
		if a[i].High != b[i].High || a[i].Writes != b[i].Writes || a[i].Rejected != b[i].Rejected {
			return i
		}
	}
	return -1
}
