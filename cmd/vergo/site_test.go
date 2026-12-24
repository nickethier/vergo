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
		match := regexp.MustCompile(`(?s)<pre id="` + id + `"[^>]*><code[^>]*>(.*?)</code>`).FindStringSubmatch(guide)
		if match == nil {
			t.Fatalf("the guide has no block %s", id)
		}
		return html.UnescapeString(match[1])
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
