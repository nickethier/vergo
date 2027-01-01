package main

import (
	"crypto/sha256"
	"encoding/hex"
	"encoding/json"
	"fmt"
	"os"
	"path/filepath"
	"regexp"
	"strings"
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
		ID    string `json:"id"`
		Stop  string `json:"stop"`
		Title string `json:"title"`
		URL   string `json:"url"`
		Text  string `json:"text"`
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
	page, err := os.ReadFile(filepath.Join(root, "experiments/tour/artifact/main.go"))
	if err != nil {
		return err
	}
	html := string(page)
	for stop := 0; stop <= 6; stop++ {
		id := fmt.Sprintf(`id="stop-%d"`, stop)
		start := strings.Index(html, id)
		if start < 0 {
			continue
		}
		end := strings.Index(html[start:], "</section>")
		if end < 0 {
			end = len(html) - start
		}
		text := stripTags(html[start : start+end])
		add(fmt.Sprintf("%d", stop), fmt.Sprintf("stop %d", stop), "#stop-"+fmt.Sprintf("%d", stop), text)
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

func stripTags(s string) string {
	s = regexp.MustCompile(`(?s)<script.*?</script>`).ReplaceAllString(s, " ")
	s = regexp.MustCompile(`<[^>]+>`).ReplaceAllString(s, " ")
	s = strings.ReplaceAll(s, "{{", " ")
	s = strings.ReplaceAll(s, "}}", " ")
	return s
}
