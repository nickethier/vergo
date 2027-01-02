package core

import (
	"fmt"
	"strings"
)

// The time that Lean takes to read a declaration grows with the square of the
// number of parentheses in it. In the model of a rule that shares functions, see
// SharedCopies, one line can have 50,000 characters, and Lean would read it for
// eight seconds. shortCertificates gives names to the groups that the quoted
// programs repeat most. These are notations, so Lean replaces them by their text
// and sees the same terms as without them. The definitions that the proofs of
// rules are about, such as implementation and step, stay as they are.

const (
	longCertificate   = 1000 // the shortest line that gets names
	longestGroup      = 1000
	mostGroups        = 40
	fewestParentheses = 60 // that a name has to save
)

func shortCertificates(model string) string {
	lines := strings.Split(model, "\n")
	var long []int
	first := -1
	for i, line := range lines {
		if first < 0 && strings.HasPrefix(line, "namespace "+CalleeNamespace(0)) {
			first = i
		}
		if i != 0 && len(line) > longCertificate && (strings.HasPrefix(lines[i-1], "def program") || strings.HasPrefix(lines[i-1], "def code")) {
			long = append(long, i)
		}
	}
	if first < 0 || len(long) == 0 {
		return model
	}
	// A group can have variables of the place where it is.
	names := []string{"set_option quotPrecheck false", "set_option hygiene false"}
	for n := range mostGroups {
		group := repeatedGroup(lines, long)
		if group == "" {
			break
		}
		name := fmt.Sprintf("§%d", n)
		names = append(names, fmt.Sprintf("local notation %q => %s", name, group))
		for _, i := range long {
			lines[i] = strings.ReplaceAll(lines[i], group, name)
		}
	}
	names = append(names, "set_option hygiene true", "set_option quotPrecheck true", "")
	return strings.Join(lines[:first], "\n") + "\n" + strings.Join(names, "\n") + strings.Join(lines[first:], "\n")
}

// repeatedGroup returns the text in parentheses whose repetitions have the most
// parentheses in these lines, or "" if no text has enough.
func repeatedGroup(lines []string, in []int) string {
	type count struct{ times, inside int }
	groups := map[string]count{}
	for _, i := range in {
		line := lines[i]
		var open, before []int
		seen, quoted := 0, false
		for j := range len(line) {
			if c := line[j:]; strings.HasPrefix(c, "«") || strings.HasPrefix(c, "»") {
				quoted = strings.HasPrefix(c, "«")
			}
			if quoted {
				continue // A name can have parentheses.
			}
			switch line[j] {
			case '(':
				open, before = append(open, j), append(before, seen)
				seen++
			case ')':
				if len(open) == 0 {
					return ""
				}
				last := len(open) - 1
				if group := line[open[last] : j+1]; len(group) < longestGroup && !strings.Contains(group, "Callee") {
					groups[group] = count{groups[group].times + 1, seen - before[last]}
				}
				open, before = open[:last], before[:last]
			}
		}
	}
	best, most := "", fewestParentheses-1
	for group, c := range groups {
		saved := (c.times - 1) * c.inside
		if c.times > 2 && (saved > most || saved == most && best != "" && group < best) {
			best, most = group, saved
		}
	}
	return best
}
