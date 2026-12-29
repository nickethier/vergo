package main

import (
	"fmt"
	"path"
	"strings"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/try"
)

const (
	proved   = "proved"
	broken   = "broken"
	unproved = "not_proved"
	blocked  = "blocked"

	// maxSummary leaves room below the 65,536 characters of a pull request
	// comment. maxValue bounds one input or message within it.
	maxSummary = 60000
	maxValue   = 600
	// maxAnnotations is how many errors, and how many warnings, GitHub shows
	// for one step.
	maxAnnotations = 10
)

type summary struct {
	response
	crashed       bool // vergo wrote no result
	allowUnproved bool
	prefix        string // the module root in the repository, "" or ending in "/"
	files         string // URL of the repository's files at this commit
	sources       map[ruleKey]ruleSource
	pullRequest   bool
	changes       []ruleChange
	compareErr    error

	models        *modelResponse // nil if the Quint checks did not run
	modelsCrashed bool
	modelsSkipped bool
	modelFiles    []string // changed files that decide what a check compares

	out strings.Builder
}

func (s *summary) with(status string) []rule {
	var out []rule
	for _, r := range s.Result.Rules {
		if r.Status == status {
			out = append(out, r)
		}
	}
	return out
}

func (s *summary) passed() bool { return s.rulesPassed() && s.modelsPassed() }

func (s *summary) rulesPassed() bool {
	switch {
	case s.crashed:
		return false
	case s.Error == nil:
		return true
	}
	return s.Error.Code == "rule_not_proved" && s.allowUnproved && len(s.with(broken)) == 0
}

// checked reports whether Vergo got as far as a result for each rule.
func (s *summary) checked() bool {
	return !s.crashed && (s.Error == nil || s.Error.Code == "rule_broken" || s.Error.Code == "rule_not_proved")
}

func (s *summary) headline() string {
	nBroken, nUnproved, nProved := len(s.with(broken)), len(s.with(unproved))+len(s.with(blocked)), len(s.with(proved))
	switch {
	case !s.checked():
		return "Vergo could not check the rules"
	case nBroken != 0:
		return "Vergo: " + count(nBroken, "rule is broken", "rules are broken")
	case nUnproved != 0:
		return "Vergo: no rule is broken, " + count(nUnproved, "is not proved yet", "are not proved yet")
	case nProved != 0:
		return "Vergo: " + count(nProved, "rule holds", "rules hold") + " for every input"
	}
	return "Vergo found no rules"
}

func count(n int, one, many string) string {
	if n == 1 {
		return "1 " + one
	}
	return fmt.Sprintf("%d %s", n, many)
}

func (s *summary) markdown() string {
	s.out.WriteString(s.modelSection())
	if s.models != nil && s.checked() && len(s.Result.Rules) == 0 && len(s.changes) == 0 && s.compareErr == nil {
		return s.out.String() // a module that uses only models needs no advice on rules
	}
	icon := "✅"
	switch {
	case !s.rulesPassed():
		icon = "❌"
	case len(s.with(unproved))+len(s.with(blocked)) != 0 || len(s.Result.Rules) == 0:
		icon = "⚠️"
	}
	fmt.Fprintf(&s.out, "## %s %s\n\n", icon, s.headline())
	switch {
	case !s.checked():
		s.problem()
	case len(s.Result.Rules) == 0:
		s.out.WriteString("A rule is a Go function in a `_test.go` file that says what must be true for every input. [How to write one](https://github.com/nickethier/vergo/blob/main/docs/rules.md)\n\n")
	default:
		fmt.Fprintf(&s.out, "**%d broken, %d unproved, %d blocked, %d proved** on %s.\n\n", len(s.with(broken)), len(s.with(unproved)), len(s.with(blocked)), len(s.with(proved)), prose(s.Result.Platform))
	}
	s.changed()
	s.broken()
	s.pending(unproved, "Unproved", "Vergo found no input that breaks these, and no proof either. They may still be true.")
	s.pending(blocked, "Blocked", "Vergo cannot model these yet, or something that they call. Vergo still looked for an input that breaks them.")
	s.proved()
	s.assumed()
	return s.out.String()
}

// list writes one entry for each item until the summary is full. It keeps
// some room so that every section can say what it left out.
func (s *summary) list(n int, entry func(int) string) {
	for i := range n {
		text := entry(i)
		if s.out.Len()+len(text) > maxSummary {
			fmt.Fprintf(&s.out, "\nThere is no room for %s here. Run `vergo verify ./...` to see all of them.\n", count(n-i, "more rule", "more rules"))
			break
		}
		s.out.WriteString(text)
	}
	s.out.WriteString("\n")
}

func (s *summary) problem() {
	if s.crashed {
		s.out.WriteString("Vergo ended without a result. The log of this step has its output.\n\n")
		return
	}
	issues := s.issues()
	if len(issues) == 0 {
		s.out.WriteString(block(s.Error.Message))
		return
	}
	if s.Error.Code == "package_load_error" {
		s.out.WriteString("The code or its tests do not compile.\n\n")
	}
	for i, issue := range issues {
		if s.out.Len() > maxSummary/2 {
			fmt.Fprintf(&s.out, "And %s.\n\n", count(len(issues)-i, "more problem", "more problems"))
			break
		}
		if issue.Location != nil {
			fmt.Fprintf(&s.out, "%s\n\n", s.link(*issue.Location))
		}
		s.out.WriteString(block(issue.Message))
	}
}

// issues leaves out the go command's list of errors when each error is also
// there with its own location.
func (s *summary) issues() []core.DiscoveryIssue {
	var placed []core.DiscoveryIssue
	for _, issue := range s.Result.Errors {
		if issue.Location != nil {
			placed = append(placed, issue)
		}
	}
	if len(placed) != 0 {
		return placed
	}
	return s.Result.Errors
}

func (s *summary) changed() {
	if !s.pullRequest {
		return
	}
	if s.compareErr != nil {
		fmt.Fprintf(&s.out, "**Changed rules are not shown**, because %s.\n\n", oneLine(s.compareErr.Error()))
		return
	}
	if len(s.changes) == 0 {
		return
	}
	fmt.Fprintf(&s.out, "### This pull request changes %s\n\n", count(len(s.changes), "rule", "rules"))
	s.out.WriteString("Check that each one still says what you mean. A weaker rule is easier to pass, and a removed rule checks nothing.\n\n")
	s.list(len(s.changes), func(i int) string {
		c := s.changes[i]
		name := "`" + c.Key.Name + "`"
		at := s.link(core.Location{File: c.Source.File, Line: c.Source.Line})
		switch c.Kind {
		case "removed":
			// The file may be gone from this commit, so there is no link.
			return fmt.Sprintf("- **Removed** %s, which was in %s%s\n", name, code(s.prefix+c.Source.File), describe(c.Source.Doc))
		case "changed":
			return fmt.Sprintf("- **Changed** %s in %s\n", name, at)
		case "helper":
			var names []string
			for _, h := range c.Helpers {
				names = append(names, code(h))
			}
			return fmt.Sprintf("- **Changed** %s in %s, through test code it uses: %s\n", name, at, strings.Join(names, ", "))
		}
		return fmt.Sprintf("- **Added** %s in %s\n", name, at)
	})
}

func (s *summary) broken() {
	rules := s.with(broken)
	if len(rules) == 0 {
		return
	}
	s.out.WriteString("### Broken\n\nVergo ran each of these with an input that breaks it. Either the code is wrong or the rule is.\n\n")
	s.list(len(rules), func(i int) string {
		r := rules[i]
		var out strings.Builder
		fmt.Fprintf(&out, "**%s** in %s%s\n\n", r.Name, s.link(r.Location), describe(s.doc(r)))
		out.WriteString(fence("go", r.failure()))
		if r.Failure == nil {
			return out.String()
		}
		for _, in := range r.Failure.Inputs {
			if note := in.Note(); note != "" {
				fmt.Fprintf(&out, "`%s` is %s.\n", in.Name, note)
			}
		}
		switch {
		case r.Failure.Unrepeatable:
			out.WriteString("A second call with this input did not fail, so the rule depends on something besides its inputs.\n")
		case !r.Failure.Hung && !r.Failure.Waits:
			fmt.Fprintf(&out, "To keep this input as a Go test, run `vergo try -run '^%s$' -save`.\n", r.Name)
		}
		return out.String() + "\n"
	})
}

func (r rule) failure() string {
	if r.Failure == nil {
		return r.Name
	}
	parts := make([]string, len(r.Failure.Inputs))
	for i, in := range r.Failure.Inputs {
		parts[i] = in.Name + "=" + shorten(in.Value)
	}
	end := "returned false"
	switch {
	case r.Failure.Hung:
		end = "did not finish"
	case r.Failure.Panic != "":
		end = oneLine(r.Failure.Panic)
	}
	return r.Name + "(" + strings.Join(parts, ", ") + ")\n// " + end
}

// pending lists the rules with a status that is neither good nor bad.
func (s *summary) pending(status, title, about string) {
	rules := s.with(status)
	if len(rules) == 0 {
		return
	}
	fmt.Fprintf(&s.out, "### %s\n\n%s\n\n", title, about)
	s.list(len(rules), func(i int) string {
		r := rules[i]
		out := fmt.Sprintf("- **%s** in %s%s", r.Name, s.link(r.Location), describe(s.doc(r)))
		if r.Reason != nil {
			out += "<br>" + prose(strings.TrimSuffix(oneLine(r.Reason.Message), ".")) + "."
		}
		if r.Tried != 0 {
			out += " " + try.NoFailure(r.Tried, r.Early)
		} else {
			out += " It was not tried with any input."
		}
		return out + "\n"
	})
}

func (s *summary) proved() {
	var clear, unclear []rule
	for _, r := range s.with(proved) {
		if len(r.Warnings) == 0 {
			clear = append(clear, r)
		} else {
			unclear = append(unclear, r)
		}
	}
	if len(unclear) != 0 {
		s.out.WriteString("### Proved, but may say too little\n\n")
		s.list(len(unclear), func(i int) string {
			r := unclear[i]
			out := fmt.Sprintf("- **%s** in %s", r.Name, s.link(r.Location))
			for _, w := range r.Warnings {
				out += "<br>" + prose(oneLine(w.Message))
			}
			return out + "\n"
		})
	}
	if len(clear) != 0 {
		s.out.WriteString("### Proved\n\n")
		fmt.Fprintf(&s.out, "<details><summary>%s for every input, according to Vergo's model of the code</summary>\n\n", count(len(clear), "rule holds", "rules hold"))
		s.list(len(clear), func(i int) string {
			return fmt.Sprintf("- **%s** in %s%s\n", clear[i].Name, s.link(clear[i].Location), describe(s.doc(clear[i])))
		})
		s.out.WriteString("</details>\n")
	}
}

// assumed says what the proofs take for granted, so that nobody has to look
// for it in the JSON result.
func (s *summary) assumed() {
	var all core.RuleAssumptions
	for _, r := range s.with(proved) {
		all.Add(r.Package+"."+r.Name, r.Assumptions, r.Variables)
	}
	lines := all.Lines()
	if len(lines) == 0 {
		return
	}
	s.out.WriteString("\n<details><summary>What these proofs assume</summary>\n\n")
	for _, line := range lines {
		text := "- " + prose(oneLine(line)) + "\n"
		if s.out.Len()+len(text) > maxSummary+3000 {
			s.out.WriteString("- There is no room for the rest here. `vergo verify ./...` prints all of them.\n")
			break
		}
		s.out.WriteString(text)
	}
	s.out.WriteString("\n</details>\n")
}

// doc is the comment above a rule, which says in words what it means.
func (s *summary) doc(r rule) string {
	return s.sources[ruleKey{path.Dir(r.Location.File), strings.HasSuffix(r.Package, "_test"), r.Name}].Doc
}

// describe formats the first paragraph of a rule's comment.
func describe(doc string) string {
	first, _, _ := strings.Cut(doc, "\n\n")
	if first = strings.TrimSpace(oneLine(first)); first == "" {
		return ""
	}
	return "<br>" + prose(first)
}

func (s *summary) link(at core.Location) string {
	name := s.prefix + at.File
	text := code(fmt.Sprintf("%s:%d", name, at.Line))
	if s.files == "" || strings.HasPrefix(at.File, "..") || path.IsAbs(at.File) {
		return text
	}
	return fmt.Sprintf("[%s](%s%s#L%d)", text, s.files, urlPath.Replace(name), at.Line)
}

// annotations put failures next to the rule in the changed files. GitHub
// makes them from the log, so they need no write access.
func (s *summary) annotations() string {
	var out strings.Builder
	counts := map[string]int{}
	add := func(level, title, message string, at *core.Location) {
		if counts[level]++; counts[level] > maxAnnotations {
			return
		}
		place := ""
		if at != nil {
			place = fmt.Sprintf("file=%s,line=%d,", property.Replace(s.prefix+at.File), at.Line)
		}
		fmt.Fprintf(&out, "::%s %stitle=%s::%s\n", level, place, property.Replace(title), command.Replace(message))
	}
	s.annotateModels(add)
	if s.crashed {
		add("error", "Vergo", "Vergo ended without a result", nil)
	} else if !s.checked() {
		for _, issue := range s.issues() {
			add("error", "Vergo could not check the rules", issue.Message, issue.Location)
		}
		if len(s.Result.Errors) == 0 {
			add("error", "Vergo could not check the rules", s.Error.Message, nil)
		}
	}
	for _, r := range s.with(broken) {
		add("error", r.Name+" is broken", r.failure(), &r.Location)
	}
	for _, r := range append(s.with(unproved), s.with(blocked)...) {
		message := "Vergo found no failing input and no proof."
		if r.Reason != nil {
			message = r.Reason.Message
		}
		add("warning", r.Name+" is not proved yet", message, &r.Location)
	}
	for _, c := range s.changes {
		if c.Kind == "removed" {
			add("warning", c.Key.Name+" was removed", "This pull request removes the rule, so nothing checks it any more.", nil)
		}
	}
	return out.String()
}

var (
	command  = strings.NewReplacer("%", "%25", "\r", "%0D", "\n", "%0A")
	property = strings.NewReplacer("%", "%25", "\r", "%0D", "\n", "%0A", ":", "%3A", ",", "%2C")
	urlPath  = strings.NewReplacer("%", "%25", " ", "%20", "#", "%23", "?", "%3F", "(", "%28", ")", "%29")
	// The text can come from a stranger's pull request. It must not become
	// markup, a link or a mention. The zero-width space stops a mention.
	markup = strings.NewReplacer("&", "&amp;", "<", "&lt;", ">", "&gt;", "@", "@\u200b", "\\", "\\\\", "`", "\\`",
		"*", "\\*", "_", "\\_", "[", "\\[", "]", "\\]", "|", "\\|", "#", "\\#", "~", "\\~", "!", "\\!", "://", ":\u200b//", "www.", "www\u200b.")
)

func oneLine(s string) string { return strings.Join(strings.Fields(s), " ") }

func prose(s string) string { return markup.Replace(shorten(s)) }

// code formats text as inline code, which cannot hold a backquote safely.
func code(s string) string { return "`" + strings.ReplaceAll(oneLine(shorten(s)), "`", "'") + "`" }

func block(s string) string { return fence("text", shorten(s)) }

// fence uses more backquotes than the text has in a row.
func fence(language, s string) string {
	mark := "```"
	for strings.Contains(s, mark) {
		mark += "`"
	}
	return mark + language + "\n" + s + "\n" + mark + "\n\n"
}

func shorten(s string) string { return shortenTo(s, maxValue) }

func shortenTo(s string, n int) string {
	if len(s) <= n {
		return s
	}
	for n > 0 && !utf8.RuneStart(s[n]) {
		n--
	}
	return s[:n] + " ... (shortened)"
}
