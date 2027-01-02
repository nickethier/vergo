package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"io"
	"net/http"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"time"
)

var guideDocs = []string{
	"README.md",
	"docs/setup.md",
	"docs/guarantees.md",
	"docs/commands.md",
	"docs/modular-contracts.md",
	"docs/design/logical-verification.md",
}

func writeGuideCorpus(root, commit, out string) error {
	type source struct {
		Path   string `json:"path"`
		SHA256 string `json:"sha256"`
		URL    string `json:"url"`
	}
	type chunk struct {
		ID     string `json:"id"`
		Stop   string `json:"stop"`
		Title  string `json:"title"`
		URL    string `json:"url"`
		Text   string `json:"text"`
		Source string `json:"source,omitempty"`
	}
	var sources []source
	var chunks []chunk
	add := func(stop, title, url, text string) {
		text = strings.Join(strings.Fields(text), " ")
		if text == "" {
			return
		}
		for len(text) > 0 {
			part := text
			if len(part) > 1200 {
				part = part[:1200]
			}
			chunks = append(chunks, chunk{
				ID: fmt.Sprintf("%s-%d", stop, len(chunks)+1), Stop: stop, Title: title, URL: url, Text: part,
			})
			text = text[len(part):]
		}
	}
	rendered, err := renderTourStops(root)
	if err != nil {
		return err
	}
	for stop, text := range rendered {
		add(stop, "stop "+stop, "#stop-"+stop, text)
	}
	hand := handWrittenChunks()
	if err := checkHandSources(root, hand); err != nil {
		return err
	}
	for _, h := range hand {
		before := len(chunks)
		add(h.Stop, h.Title, h.URL, h.Text)
		for i := before; i < len(chunks); i++ {
			chunks[i].Source = h.Source
		}
	}
	bundle, err := os.ReadFile(filepath.Join(out, "bundle.json"))
	if err != nil {
		return err
	}
	var recorded map[string]any
	if err := json.Unmarshal(bundle, &recorded); err != nil {
		return err
	}
	addRecorded := func(stop, title string, v any) {
		raw, _ := json.Marshal(v)
		add(stop, title, "#stop-"+stop, string(raw))
	}
	if refund, ok := recorded["refund"].(map[string]any); ok {
		addRecorded("1", "refund recordings", refund)
	}
	if proofs, ok := recorded["proofs"].(map[string]any); ok {
		addRecorded("3", "proof recordings", proofs)
	}
	if checker, ok := recorded["checker"].(map[string]any); ok {
		addRecorded("5", "checker recordings", checker)
	}
	for _, path := range guideDocs {
		body, err := gitShow(root, commit, path)
		if err != nil {
			return err
		}
		sum := sha256.Sum256(body)
		url := "https://github.com/nickethier/vergo/blob/" + commit + "/" + path
		sources = append(sources, source{Path: path, SHA256: hex.EncodeToString(sum[:]), URL: url})
		parts := regexp.MustCompile(`(?m)^#+ `).Split(string(body), -1)
		heads := regexp.MustCompile(`(?m)^#+ (.+)$`).FindAllStringSubmatch(string(body), -1)
		for i, part := range parts {
			title := path
			if i > 0 && i-1 < len(heads) {
				title = heads[i-1][1]
			}
			add("doc", title, url, part)
		}
	}
	rawChunks, _ := json.Marshal(chunks)
	sum := sha256.Sum256(rawChunks)
	doc := map[string]any{
		"commit": commit, "hash": hex.EncodeToString(sum[:]), "sources": sources, "chunks": chunks,
	}
	encoded, err := json.MarshalIndent(doc, "", "  ")
	if err != nil {
		return err
	}
	return os.WriteFile(filepath.Join(out, "guide-corpus.json"), append(encoded, '\n'), 0o644)
}

func renderTourStops(root string) (map[string]string, error) {
	dir := filepath.Join(root, "experiments/tour/artifact")
	bin := filepath.Join(os.TempDir(), "vergo-tour-corpus")
	build := exec.Command("go", "build", "-o", bin, ".")
	build.Dir = dir
	build.Env = append(os.Environ(), "GOWORK=off")
	if out, err := build.CombinedOutput(); err != nil {
		return nil, fmt.Errorf("build tour: %s", out)
	}
	cmd := exec.Command(bin)
	cmd.Env = append(os.Environ(), "PORT=8127", "DB_PATH="+filepath.Join(os.TempDir(), "vergo-tour-corpus.db"))
	if err := cmd.Start(); err != nil {
		return nil, err
	}
	defer cmd.Process.Kill()
	var page string
	for i := 0; i < 40; i++ {
		res, err := http.Get("http://127.0.0.1:8127/?edit=miss&fn=accept&ver=miss&res=orig&step=12&refund=wrap")
		if err == nil {
			body, _ := io.ReadAll(res.Body)
			res.Body.Close()
			page = string(body)
			break
		}
		time.Sleep(100 * time.Millisecond)
	}
	if page == "" {
		return nil, fmt.Errorf("tour did not start for corpus render")
	}
	out := map[string]string{}
	for stop := 0; stop <= 6; stop++ {
		id := fmt.Sprintf(`id="stop-%d"`, stop)
		start := strings.Index(page, id)
		if start < 0 {
			continue
		}
		end := strings.Index(page[start:], "</section>")
		if end < 0 {
			end = len(page) - start
		}
		out[fmt.Sprintf("%d", stop)] = stripTags(page[start : start+end])
	}
	return out, nil
}

type handChunk struct {
	Stop, Title, URL, Text, Source string
}

// handWrittenChunks are corpus notes that are not rendered from page HTML.
// Each Source is a rendered stop anchor or a repository file path.
func handWrittenChunks() []handChunk {
	return []handChunk{
		{"0", "stop 0 edit", "#stop-0", "The Accept edit can be switched on in stop 0. It changes nothing in these schedules because the schedule never issues token 4. The edit rejects the valid pair token 4 and high 4. The edit is not limited to stop 3. Stop 3 records that the same Accept edit passes go test and fails the proof.", "#stop-0"},
		{"0", "stop 0 fencing", "#stop-0", "Fencing accepts a write when the token is nonzero and greater than or equal to the high token. Equal tokens are accepted. Protect in fenced/lease.go calls kernel.Accept on every write, and the fencing switch belongs to the tour harness, which swaps in an accept-all handler when fencing is off.", "#stop-0; experiments/tour/artifact/fenced/lease.go; experiments/tour/artifact/harness.go"},
		{"4", "stop 4 original Go", "#stop-4", "On the original Go replay, the delayed write at step 12 is rejected because token 1 is below the high token 2. Fencing accepts a write when the token is greater than or equal to the high token, so equal tokens are accepted. The original Go matched the Quint model on the delayed-write replay.", "#stop-4"},
		{"4", "stop 4 buggy Go", "#stop-4", "On the buggy Go replay, Accept returns true for every token, so the delayed write at step 12 is accepted even though token 1 is below the high token 2.", "#stop-4"},
		{"5", "stop 5 native prove", "#stop-5", "Stop 5 says that at this pin, vergo prove -policy native checks selected scalar rules that always return, and that this page checks only the recorded certificate bytes against the recorded obligation bytes. Stop 5 also says the page does not run vergo prove. Stop 6 shows the full command ./vergo prove -policy native -run '^RuleInverse64$' ./internal/proofbench/testdata/scalar. The live checker runs on recorded certificate bytes, not on vergo prove.", "#stop-5; #stop-6"},
		{"6", "stop 6 install", "#stop-6", "go install github.com/nickethier/vergo/cmd/vergo@latest installs v0.5.0. v0.5.0 has no prove command and no --contracts flag. Native prove needs a clone of the pinned commit and go build.", "#stop-6"},
		{"1", "stop 1 refund versions", "#stop-1", "Stop 1 has two refund versions. The wrapping return is the buggy version. Its counterexample is paid=1, refunded=1, amount=18446744073709551615. The fixed return is a different version. Both versions print the same go test output. The fixed return has no counterexample on this page. The recorded vergo verify result for the fixed return is proved.", "#stop-1; experiments/tour/artifact/data/bundle.json"},
		{"6", "stop 6 prove policies", "#stop-6", "vergo prove requires -policy. The policy values are native, lean, both, and replay. native means Go checks each proof certificate. lean means Lean proves and audits each scalar goal. both means the two engines check independently. replay means Go checks each certificate and Lean reconstructs the exact derivation. lean is not the only policy that runs Lean. both and replay use Lean too.", "docs/commands.md; cmd/vergo/scalar_prove.go"},
		{"6", "stop 6 v0.5.0 install", "#stop-6", "go install github.com/nickethier/vergo/cmd/vergo@latest installs v0.5.0. That install can run vergo verify, which proves rules with Lean. v0.5.0 has no prove command and no --contracts flag. vergo prove and vergo verify --contracts need a build from the pinned commit.", "#stop-6; docs/setup.md; README.md"},
		{"6", "stop 6 lean for verify", "#stop-6", "Lean must be installed to run vergo verify. vergo setup installs Lean. vergo scan, vergo rules, and vergo try work without Lean.", "docs/setup.md; README.md"},
		{"1", "stop 1 CanRefund wrapping return", "#stop-1", "The wrapping return is in CanRefund: return refunded+amount <= paid. RuleCanRefund is the rule that checks CanRefund. The wrapping return is not in RuleCanRefund.", "README.md; examples/rules/refund/README.md"},
	}
}

func checkHandSources(root string, hand []handChunk) error {
	if len(hand) == 0 {
		return fmt.Errorf("no hand-written corpus chunks")
	}
	for _, h := range hand {
		if strings.TrimSpace(h.Source) == "" {
			return fmt.Errorf("hand-written chunk %q has no source note", h.Title)
		}
		for _, part := range strings.Split(h.Source, ";") {
			part = strings.TrimSpace(part)
			if part == "" {
				return fmt.Errorf("hand-written chunk %q has an empty source", h.Title)
			}
			if regexp.MustCompile(`^#stop-[0-6]$`).MatchString(part) {
				continue
			}
			if strings.Contains(part, "..") || filepath.IsAbs(part) || strings.ContainsAny(part, " \t") {
				return fmt.Errorf("hand-written chunk %q source %q is not a file path or rendered stop anchor", h.Title, part)
			}
			if _, err := os.Stat(filepath.Join(root, part)); err != nil {
				return fmt.Errorf("hand-written chunk %q source %q: %w", h.Title, part, err)
			}
		}
	}
	return nil
}

func stripTags(s string) string {
	s = regexp.MustCompile(`(?s)<script.*?</script>`).ReplaceAllString(s, " ")
	s = regexp.MustCompile(`<[^>]+>`).ReplaceAllString(s, " ")
	s = strings.ReplaceAll(s, "{{", " ")
	s = strings.ReplaceAll(s, "}}", " ")
	return s
}
