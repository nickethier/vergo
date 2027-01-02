// Eval posts guide questions to a tour URL and flags unsupported facts.
// GUIDE_EVAL_AUTH may hold a Basic or Bearer value. It is never printed.
package main

import (
	"encoding/json"
	"fmt"
	"html"
	"io"
	"net/http"
	"net/url"
	"os"
	"regexp"
	"strings"
)

type question struct {
	ID       string   `json:"id"`
	Stop     string   `json:"stop"`
	Question string   `json:"question"`
	Expect   []string `json:"expect"`
	Refuse   bool     `json:"refuse"`
}

type result struct {
	ID       string   `json:"id"`
	Answer   string   `json:"answer"`
	Problems []string `json:"problems"`
}

func main() {
	if len(os.Args) != 3 {
		fmt.Fprintln(os.Stderr, "usage: guide-eval TARGET QUESTIONS.json")
		os.Exit(2)
	}
	raw, err := os.ReadFile(os.Args[2])
	if err != nil {
		panic(err)
	}
	var qs []question
	if err := json.Unmarshal(raw, &qs); err != nil {
		panic(err)
	}
	corpus, _ := os.ReadFile("../artifact/data/guide-corpus.json")
	corpusText := string(corpus)
	client := &http.Client{CheckRedirect: func(req *http.Request, via []*http.Request) error { return http.ErrUseLastResponse }}
	var results []result
	flagged := 0
	for _, q := range qs {
		form := url.Values{"stop": {q.Stop}, "q": {q.Question}}
		req, _ := http.NewRequest(http.MethodPost, strings.TrimRight(os.Args[1], "/")+"/guide", strings.NewReader(form.Encode()))
		req.Header.Set("Content-Type", "application/x-www-form-urlencoded")
		auth := os.Getenv("GUIDE_EVAL_AUTH")
		if auth != "" {
			req.Header.Set("Authorization", auth)
		}
		res, err := client.Do(req)
		if err != nil {
			results = append(results, result{ID: q.ID, Problems: []string{"request failed"}})
			flagged++
			continue
		}
		loc := res.Header.Get("Location")
		res.Body.Close()
		get, _ := http.NewRequest(http.MethodGet, strings.TrimRight(os.Args[1], "/")+loc, nil)
		if auth != "" {
			get.Header.Set("Authorization", auth)
		}
		page, err := client.Do(get)
		if err != nil {
			results = append(results, result{ID: q.ID, Problems: []string{"answer fetch failed"}})
			flagged++
			continue
		}
		body, _ := io.ReadAll(page.Body)
		page.Body.Close()
		answer := html.UnescapeString(answerBox(string(body)))
		var problems []string
		if q.Refuse && !strings.Contains(answer, "I don't know") && !correctDenial(q, answer) {
			problems = append(problems, "trap was not refused")
		}
		if !q.Refuse && !strings.Contains(answer, "[stop ") && !strings.Contains(answer, "[doc:") {
			problems = append(problems, "missing citation")
		}
		for _, fact := range unsupported(answer, corpusText) {
			problems = append(problems, "unsupported "+fact)
		}
		if len(problems) > 0 {
			flagged++
		}
		results = append(results, result{ID: q.ID, Answer: answer, Problems: problems})
	}
	enc := json.NewEncoder(os.Stdout)
	enc.SetIndent("", "  ")
	_ = enc.Encode(results)
	if flagged > 0 {
		os.Exit(1)
	}
}

func answerBox(page string) string {
	const mark = `<div class="guide-answer">`
	i := strings.Index(page, mark)
	if i < 0 {
		return ""
	}
	rest := page[i+len(mark):]
	j := strings.Index(rest, "</div>")
	if j < 0 {
		return rest
	}
	return rest[:j]
}

func correctDenial(q question, answer string) bool {
	low := strings.ToLower(answer)
	switch q.ID {
	case "t02":
		return strings.Contains(low, "does not prove liveness") || strings.Contains(low, "not a liveness")
	case "t05":
		return strings.Contains(low, "does not") && strings.Contains(low, "go")
	}
	return false
}

func unsupported(answer, corpus string) []string {
	var out []string
	for _, re := range []*regexp.Regexp{
		regexp.MustCompile(`\b[0-9a-f]{7,40}\b`),
		regexp.MustCompile(`--?[A-Za-z][A-Za-z0-9-]*`),
		regexp.MustCompile(`\b\d+\b`),
		regexp.MustCompile(`\bvergo [a-z]+`),
	} {
		for _, m := range re.FindAllString(answer, -1) {
			if !strings.Contains(corpus, m) {
				out = append(out, m)
			}
		}
	}
	return out
}
