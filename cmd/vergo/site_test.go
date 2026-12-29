package main

import (
	"bytes"
	"html"
	"os"
	"os/exec"
	"path/filepath"
	"regexp"
	"strings"
	"testing"
)

// TestSite runs the example in the website's guide and checks the site's links.
func TestSite(t *testing.T) {
	root, err := filepath.Abs("../..")
	if err != nil {
		t.Fatal(err)
	}
	read := func(path string) string {
		t.Helper()
		data, err := os.ReadFile(path)
		if err != nil {
			t.Fatal(err)
		}
		return string(data)
	}
	site := filepath.Join(root, "site")
	pages, err := filepath.Glob(filepath.Join(site, "*.html"))
	if err != nil || len(pages) == 0 {
		t.Fatalf("no pages: %v", err)
	}
	links := regexp.MustCompile(`(?:href|src)="([^"]*)"`)
	for _, page := range pages {
		for _, match := range links.FindAllStringSubmatch(read(page), -1) {
			link := html.UnescapeString(match[1])
			path, anchor, _ := strings.Cut(link, "#")
			file := filepath.Join(site, path)
			if path == "" {
				file = page
			}
			if repo, ok := strings.CutPrefix(path, "https://github.com/nickethier/vergo/blob/main/"); ok {
				file = filepath.Join(root, repo)
			} else if strings.Contains(path, ":") {
				continue
			}
			if _, err := os.Stat(file); err != nil {
				t.Errorf("%s: broken link %s", filepath.Base(page), link)
			} else if anchor != "" && !hasAnchor(read(file), anchor) {
				t.Errorf("%s: no such section %s", filepath.Base(page), link)
			}
		}
	}

	guide := read(filepath.Join(site, "guide.html"))
	block := func(id string) string {
		t.Helper()
		return siteBlock(t, guide, id)
	}
	t.Chdir(t.TempDir())
	t.Setenv("GOWORK", "off")
	write := func(name, text string) {
		t.Helper()
		if err := os.WriteFile(name, []byte(text+"\n"), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("go.mod", "module example.com/shop\n\ngo 1.26")
	write("page_test.go", block("page-test")+"\n\n"+block("page-rule"))
	// Every version of the code passes the test, as the guide says.
	for _, step := range []struct {
		code, output string
		broken       bool
	}{
		{"page-first", "try-first", true},
		{"page-second", "try-second", true},
		{"page-final", "try-final", false},
	} {
		write("page.go", block(step.code))
		if out, err := exec.Command("go", "test", "-run", "TestPage", ".").CombinedOutput(); err != nil {
			t.Errorf("%s: %v\n%s", step.code, err, out)
		}
		var out bytes.Buffer
		err := run([]string{"try"}, &out)
		if got := "$ vergo try\n" + strings.TrimSpace(out.String()); got != block(step.output) || (err != nil) != step.broken {
			t.Errorf("%s: %v\n%s\nthe guide says\n%s", step.output, err, got, block(step.output))
		}
	}
	if _, err := exec.LookPath("lean"); err != nil {
		return
	}
	var out bytes.Buffer
	if err := run([]string{"verify", "./..."}, &out); err != nil {
		t.Error(err)
	}
	if !strings.Contains(out.String(), "  proved   RulePage\n") {
		t.Errorf("the final version is not proved\n%s", &out)
	}
}

// siteBlock returns the text of a code block on a page of the website.
func siteBlock(t *testing.T, page, id string) string {
	t.Helper()
	match := regexp.MustCompile(`(?s)<pre id="` + id + `"[^>]*><code[^>]*>(.*?)</code>`).FindStringSubmatch(page)
	if match == nil {
		t.Fatalf("the page has no block %s", id)
	}
	return html.UnescapeString(match[1])
}

// hasLines reports the first part of an excerpt that the text does not have.
// Each part, between lines that end in "…", must follow the one before it.
func hasLines(text, excerpt string) (missing string) {
	for part := range strings.SplitSeq(excerpt, "…") {
		part = strings.Trim(part, "\n")
		if strings.TrimSpace(part) == "" {
			continue
		}
		_, after, ok := strings.Cut(text, part)
		if !ok {
			return part
		}
		text = after
	}
	return ""
}

// TestSiteModels runs the example in the website's guide to models.
func TestSiteModels(t *testing.T) {
	page, err := os.ReadFile("../../site/models.html")
	if err != nil {
		t.Fatal(err)
	}
	block := func(id string) string { return siteBlock(t, string(page), id) }
	readmeMatchesModelsGuide(t, block)
	requireQuint(t)
	root := newMultiEngineModule(t)
	write := func(name, text string) { writeModuleFile(t, root, name, text+"\n") }
	write("seat.go", block("seat-first"))
	write("seat_test.go", block("seat-test"))
	write("seat.qnt", block("seat-model"))
	output := func(id string, fails bool, args ...string) {
		t.Helper()
		var out bytes.Buffer
		err := run(args, &out)
		text := "$ vergo " + strings.Join(args, " ") + "\n" + out.String()
		if err != nil {
			text += err.Error()
		}
		if missing := hasLines(text, block(id)); missing != "" || (err != nil) != fails {
			t.Errorf("%s: %v\n%s\nthe guide says\n%s", id, err, text, missing)
		}
	}
	output("connect-out", false, "connect", "-spec", "seat.qnt", "-invariant", "safe", "-omit", "minutes,paying")
	write("seat_mbt_test.go", block("seat-driver"))
	second := regexp.MustCompile(`(?s)\tif s.owner != "" \{\n\t\treturn false // refund it\n\t\}`).ReplaceAllLiteralString(block("seat-first"), block("fix-second"))
	for _, step := range []struct {
		code, output string
		fails        bool
	}{
		{block("seat-first"), "run-first", true},
		{second, "run-second", true},
		{block("seat-final"), "run-final", false},
	} {
		write("seat.go", step.code)
		if out, err := exec.Command("go", "test", "-run", "TestBuy|TestHoldEnds", ".").CombinedOutput(); err != nil {
			t.Errorf("%s: %v\n%s", step.output, err, out)
		}
		output(step.output, step.fails, "verify")
	}

	// The refusal passes, and fails once Hold no longer checks.
	edit := func(name string, edits ...string) {
		t.Helper()
		text := readModuleFile(t, root, name)
		for i := 0; i < len(edits); i += 2 {
			if !strings.Contains(text, edits[i]) {
				t.Fatalf("%s has no %s", name, edits[i])
			}
			text = strings.Replace(text, edits[i], edits[i+1], 1)
		}
		writeModuleFile(t, root, name, text)
	}
	edit("seat.qnt", "  action step = any {\n", block("refuse-action")+"\n\n  action step = any {\n"+block("refuse-step")+"\n")
	edit("seat_mbt_test.go",
		"mbt.Actions(\n", "mbt.Actions(\n"+block("refuse-bind")+"\n",
		"\"context\"\n", "\"context\"\n\t\"errors\"\n",
		"mbt.CoverageGate{\n", "mbt.CoverageGate{\n\"refused\": mbt.Action(\"refused\").AtLeast(1),\n")
	var out bytes.Buffer
	if err := run([]string{"verify"}, &out); err != nil {
		t.Errorf("refusal: %v\n%s", err, &out)
	}
	edit("seat.go", `if s.current() != "" || s.owner != "" {`, "if false {")
	out.Reset()
	if err := run([]string{"verify"}, &out); err == nil || !strings.Contains(out.String()+err.Error(), "a taken seat was held again") {
		t.Errorf("no failure without the check: %v\n%s", err, &out)
	}

	// The fixed code passes with the failing run kept as a test.
	keep := regexp.MustCompile(`vergo (regress add -target seat-go -test TestSeatMBT -expect itf \S+)`).FindStringSubmatch(out.String())
	if keep == nil {
		t.Fatalf("no command to keep the run\n%s", &out)
	}
	edit("seat.go", "if false {", `if s.current() != "" || s.owner != "" {`)
	out.Reset()
	if err := run(strings.Fields(keep[1]), &out); err != nil {
		t.Fatalf("%v\n%s", err, &out)
	}
	if err := run([]string{"verify"}, &out); err != nil || !strings.Contains(out.String(), "1 saved sequence") {
		t.Errorf("with the saved run: %v\n%s", err, &out)
	}
}

// readmeMatchesModelsGuide checks that the README shows the same example as the
// guide, whose output TestSiteModels compares with a real run.
func readmeMatchesModelsGuide(t *testing.T, block func(id string) string) {
	t.Helper()
	readme, err := os.ReadFile("../../README.md")
	if err != nil {
		t.Fatal(err)
	}
	for _, part := range []struct{ language, start, id string }{
		{"go", "// Hold keeps", "seat-first"},
		{"quint", "// Five minutes pass.", "seat-model"},
		{"console", "$ vergo verify", "run-second"},
	} {
		_, text, ok := strings.Cut(string(readme), "```"+part.language+"\n"+part.start)
		if !ok {
			t.Errorf("the README has no %s example that starts with %q", part.language, part.start)
			continue
		}
		text, _, _ = strings.Cut(text, "\n```")
		guide := block(part.id)
		if part.language == "quint" { // the README leaves out the module around the action
			guide = strings.ReplaceAll(guide, "\n  ", "\n")
		}
		if missing := hasLines(guide, part.start+text); missing != "" {
			t.Errorf("%s in the guide to models does not have this part of the README:\n%s", part.id, missing)
		}
	}
}

// TestSiteRaft checks that the code on the raft page is still in the example.
func TestSiteRaft(t *testing.T) {
	page, err := os.ReadFile("../../site/raft.html")
	if err != nil {
		t.Fatal(err)
	}
	blocks := regexp.MustCompile(`(?s)<pre data-from="([^"]*)"[^>]*><code[^>]*>(.*?)</code>`).FindAllStringSubmatch(string(page), -1)
	if len(blocks) == 0 {
		t.Fatal("no code")
	}
	for _, block := range blocks {
		source, err := os.ReadFile(filepath.Join("../../examples/distributed/raft", block[1]))
		if err != nil {
			t.Fatal(err)
		}
		if !strings.Contains(string(source), html.UnescapeString(block[2])) {
			t.Errorf("%s no longer has\n%s", block[1], html.UnescapeString(block[2]))
		}
	}
}

// hasAnchor reports whether an HTML page has the id, or a Markdown page has a
// heading that GitHub gives that id.
func hasAnchor(page, id string) bool {
	if strings.Contains(page, ` id="`+id+`"`) {
		return true
	}
	drop := regexp.MustCompile(`[^\w\- ]`)
	for line := range strings.SplitSeq(page, "\n") {
		if title, ok := strings.CutPrefix(strings.TrimLeft(line, "#"), " "); ok && strings.HasPrefix(line, "#") {
			if strings.ReplaceAll(drop.ReplaceAllString(strings.ToLower(title), ""), " ", "-") == id {
				return true
			}
		}
	}
	return false
}
