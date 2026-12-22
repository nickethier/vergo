package check

import (
	"regexp"
	"strconv"
	"strings"
)

// Diagnostic identifies a position in generated Lean source, before mapping
// back to any caller-supplied proof. Lean reports lines from 1, columns from 0.
type Diagnostic struct {
	Module   string     `json:"module"`
	File     string     `json:"file"`
	Line     int        `json:"line"`
	Column   int        `json:"column"`
	Severity string     `json:"severity"`
	Message  string     `json:"message"`
	Goals    []LeanGoal `json:"goals,omitempty"`
	// Source is the same position in the authored file, when it is known.
	Source *Position `json:"source,omitempty"`
}

// Position is a line from 1 and a column from 0, as Lean counts them.
type Position struct {
	File   string `json:"file"`
	Line   int    `json:"line"`
	Column int    `json:"column"`
}

// LeanGoal keeps each printed context with its own target. Lean can group
// several names in a declaration, or wrap a type across several lines.
type LeanGoal struct {
	Case       string   `json:"case,omitempty"`
	Hypotheses []string `json:"hypotheses"`
	Goal       string   `json:"goal"`
}

var diagnosticHeader = regexp.MustCompile(`^(.*\.lean|<stdin>):([0-9]+):([0-9]+): (error|warning|info):[ \t]*`)

// Diagnostics provides advisory structure for Lean 4.22 text output. A single
// error can describe several goals. Keep the entire message even if it has
// no recognizable context. Only RunModules and the axiom audit decide success.
func Diagnostics(out string) []Diagnostic {
	lines := strings.Split(strings.ReplaceAll(out, "\r\n", "\n"), "\n")
	result := []Diagnostic{}
	start := 0
	finish := func(end int) {
		if len(result) == 0 {
			return
		}
		d := &result[len(result)-1]
		d.Message = strings.TrimSpace(strings.Join(lines[start:end], "\n"))
		d.Goals = leanGoals(lines[start:end])
	}
	for i, line := range lines {
		m := diagnosticHeader.FindStringSubmatch(line)
		if m == nil {
			continue
		}
		row, e1 := strconv.Atoi(m[2])
		col, e2 := strconv.Atoi(m[3])
		if e1 != nil || e2 != nil {
			continue
		}
		finish(i)
		start = i
		lines[i] = line[len(m[0]):]
		// RunModules invokes Lean on a relative path such as Vergo/Proof.lean.
		module := strings.TrimSuffix(m[1], ".lean")
		module = strings.NewReplacer("/", ".", "\\", ".").Replace(module)
		result = append(result, Diagnostic{
			Module: module, File: m[1], Line: row, Column: col, Severity: m[4],
		})
	}
	finish(len(lines))
	return result
}

func leanGoals(lines []string) []LeanGoal {
	var goals []LeanGoal
	g := LeanGoal{Hypotheses: []string{}}
	for i := 0; i < len(lines); {
		start := i
		line := lines[i]
		i++
		// Indented continuation lines belong to the preceding declaration
		// or target. Ignore indented examples in an error's explanation.
		for i < len(lines) && strings.HasPrefix(lines[i], " ") {
			i++
		}
		switch {
		case strings.HasPrefix(line, "case "):
			g = LeanGoal{Case: strings.TrimPrefix(line, "case "), Hypotheses: []string{}}
		case strings.HasPrefix(line, "⊢ ") || line == "⊢":
			g.Goal = strings.TrimSpace(strings.TrimPrefix(strings.Join(lines[start:i], "\n"), "⊢"))
			goals = append(goals, g)
			g = LeanGoal{Hypotheses: []string{}}
		case strings.Contains(line, " : ") || strings.HasSuffix(line, " :"):
			g.Hypotheses = append(g.Hypotheses, strings.Join(lines[start:i], "\n"))
		default:
			g = LeanGoal{Hypotheses: []string{}}
		}
	}
	return goals
}
