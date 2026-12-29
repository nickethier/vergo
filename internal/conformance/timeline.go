package conformance

import (
	"fmt"
	"math/big"
	"slices"
	"strconv"
	"strings"
	"unicode"
	"unicode/utf8"

	"github.com/nickethier/vergo/internal/itf"
)

// TimelineStep is one step of a trace. Step zero is the initial state, which
// the driver sets up in Reset.
type TimelineStep struct {
	Step   int    `json:"step"`
	Action string `json:"action"`
	Picks  string `json:"picks"`
	// Call shows the action and its picks as a call, as in reserve(n: 2).
	Call string `json:"call,omitempty"`
	// Changes lists what the step changed in the model. For step zero it is
	// the whole state.
	Changes string `json:"changes,omitempty"`
	// PacketID is a decimal string to preserve Quint integers.
	PacketID string `json:"packet_id,omitempty"`
	Mismatch bool   `json:"mismatch,omitempty"`
}

const (
	firstSteps = 20
	lastSteps  = 80
	callText   = 200
	changeText = 160
	// A shorter value than this is clearer than the name of its pick.
	namedValue = 20
)

// Timeline shows the steps of tr up to last. Of a very long trace it keeps the
// first and the last ones. The trace may continue, and #meta.index need not be
// the execution step.
func Timeline(tr *itf.Trace, last int) []TimelineStep {
	last = min(last, len(tr.States)-1)
	var rows []TimelineStep
	for i := 0; i <= last; i++ {
		if last >= firstSteps+lastSteps && i == firstSteps {
			i = last - lastSteps + 1
		}
		s := tr.States[i]
		row := TimelineStep{Step: i, Action: timelineText(s.Action, 80), Picks: timelineText(s.Picks.String(), 240)}
		if i == 0 {
			row.Action = "reset"
			row.Changes = stateText(s.Vars)
		} else {
			if s.Action != "" {
				row.Call = timelineText(call(s), callText)
			}
			row.Changes = joinChanges(changes(tr.States[i-1].Vars, s))
		}
		if s.Action == "deliver" || s.Action == "drop" || s.Action == "duplicate" {
			// Only these actions use id for a packet in Vergo's network models.
			v, _ := s.Picks.Raw("id")
			if n, ok := v.(*big.Int); ok && n.BitLen() <= 256 {
				row.PacketID = n.String()
			}
		}
		rows = append(rows, row)
	}
	return rows
}

// MismatchTimeline is the Timeline of a trace whose step last disagreed.
func MismatchTimeline(tr *itf.Trace, last int) []TimelineStep {
	rows := Timeline(tr, last)
	if len(rows) > 0 {
		rows[len(rows)-1].Mismatch = true
	}
	return rows
}

// EventTimeline shows recorded events and the state of the model after each.
// The first state is the one before events[0].
func EventTimeline(states []any, events []string) []TimelineStep {
	tr := new(itf.Trace)
	for i, v := range states {
		vars, ok := v.(map[string]any)
		if !ok {
			vars = map[string]any{"state": v}
		}
		tr.States = append(tr.States, itf.State{Index: i, Vars: vars})
	}
	rows := Timeline(tr, len(states)-1)
	for i, row := range rows {
		if row.Step > 0 {
			rows[i].Action = timelineText(events[row.Step-1], 80)
			rows[i].Call = timelineText(events[row.Step-1], callText)
		}
	}
	return rows
}

func call(s itf.State) string {
	var args []string
	for _, name := range s.Picks.Keys() {
		v, _ := s.Picks.Raw(name)
		args = append(args, name+": "+itf.Format(v))
	}
	return s.Action + "(" + strings.Join(args, ", ") + ")"
}

// Quint qualifies the variables of an instance, as in main::instance::x.
func shortVar(name string) string {
	return name[strings.LastIndex(name, ":")+1:]
}

func stateText(vars map[string]any) string {
	var parts []string
	for _, name := range sortedNames(vars) {
		parts = append(parts, shortVar(name)+" = "+itf.Format(vars[name]))
	}
	return joinChanges(parts)
}

// joinChanges puts the short parts first if there is no room for all.
func joinChanges(parts []string) string {
	text := strings.Join(parts, ", ")
	if len(text) <= changeText {
		return text
	}
	parts = slices.Clone(parts)
	slices.SortStableFunc(parts, func(a, b string) int { return len(a) - len(b) })
	return timelineText(strings.Join(parts, ", "), changeText)
}

func sortedNames(m map[string]any) []string {
	var names []string
	for name := range m {
		names = append(names, name)
	}
	slices.Sort(names)
	return names
}

// changes lists the parts of the state that differ, in their new form.
func changes(before map[string]any, after itf.State) []string {
	c := changeList{picks: map[string]string{}}
	for _, name := range after.Picks.Keys() {
		v, _ := after.Picks.Raw(name)
		if text := itf.Format(v); len(text) >= namedValue && c.picks[text] == "" {
			c.picks[text] = name
		}
	}
	for _, name := range sortedNames(after.Vars) {
		c.add(shortVar(name), before[name], after.Vars[name])
	}
	return c.out
}

type changeList struct {
	out []string
	// picks has the names of the long picks. The step already shows their
	// values, so a change only names them.
	picks map[string]string
}

func (c *changeList) value(v any) string {
	text := itf.Format(v)
	if name := c.picks[text]; name != "" {
		return name
	}
	return text
}

func (c *changeList) add(path string, before, after any) {
	if itf.Format(before) == itf.Format(after) {
		return
	}
	switch b := before.(type) {
	case map[string]any:
		if a, ok := after.(map[string]any); ok {
			c.addMap(b, a, func(key string) string { return path + key }, fieldName)
			return
		}
	case itf.Map:
		if a, ok := after.(itf.Map); ok {
			c.addMap(entries(b), entries(a), func(key string) string { return path + "[" + key + "]" }, nil)
			return
		}
	case []any:
		if a, ok := after.([]any); ok && len(a) >= len(b) {
			for i := range a {
				p := path + "[" + strconv.Itoa(i) + "]"
				if i < len(b) {
					c.add(p, b[i], a[i])
				} else {
					c.say(p + " = " + c.value(a[i]))
				}
			}
			return
		}
	case itf.Set:
		if a, ok := after.(itf.Set); ok {
			c.addSet(path, missing(b, a), missing(a, b))
			return
		}
	}
	c.say(path + " = " + c.value(after))
}

func (c *changeList) say(change string) { c.out = append(c.out, change) }

func (c *changeList) addSet(path string, gone, added []any) {
	// A step often picks a message and marks it as answered.
	if len(gone) == 1 && len(added) == 1 {
		name := c.picks[itf.Format(gone[0])]
		if fields := changedFields(gone[0], added[0]); name != "" && fields != "" {
			c.say(name + " in " + path + " gets " + fields)
			return
		}
	}
	for _, e := range gone {
		c.say(path + " loses " + c.value(e))
	}
	for _, e := range added {
		c.say(path + " gains " + c.value(e))
	}
}

// changedFields lists the fields of record after that differ from before. It
// is empty if most of them do, or if these are no records of the same type.
func changedFields(before, after any) string {
	b, ok := before.(map[string]any)
	a, ok2 := after.(map[string]any)
	if !ok || !ok2 || !slices.Equal(sortedNames(b), sortedNames(a)) {
		return ""
	}
	var out []string
	for _, name := range sortedNames(a) {
		if v := itf.Format(a[name]); v != itf.Format(b[name]) {
			out = append(out, strings.TrimPrefix(fieldName(name), ".")+" = "+v)
		}
	}
	if len(out)*2 > len(a) {
		return ""
	}
	return strings.Join(out, " and ")
}

// missing returns the elements of a that b does not have.
func missing(a, b itf.Set) []any {
	has := map[string]bool{}
	for _, e := range b.Elements {
		has[itf.Format(e)] = true
	}
	var out []any
	for _, e := range a.Elements {
		if !has[itf.Format(e)] {
			out = append(out, e)
		}
	}
	return out
}

func (c *changeList) addMap(before, after map[string]any, at func(string) string, name func(string) string) {
	all := sortedNames(before)
	for key := range after {
		if _, ok := before[key]; !ok {
			all = append(all, key)
		}
	}
	slices.Sort(all)
	for _, key := range all {
		shown := key
		if name != nil {
			shown = name(key)
		}
		b, had := before[key]
		a, has := after[key]
		switch {
		case !has:
			c.say(at(shown) + " is removed")
		case !had:
			c.say(at(shown) + " = " + c.value(a))
		default:
			c.add(at(shown), b, a)
		}
	}
}

// fieldName matches the paths of itf.DiffState.
func fieldName(key string) string {
	for i, c := range key {
		if c != '_' && !unicode.IsLetter(c) && (i == 0 || !unicode.IsDigit(c)) {
			return "[" + strconv.Quote(key) + "]"
		}
	}
	return "." + key
}

func entries(m itf.Map) map[string]any {
	out := make(map[string]any, len(m.Entries))
	for _, e := range m.Entries {
		out[itf.Format(e.Key)] = e.Value
	}
	return out
}

// FormatTimeline shows one step per line, with what it changed in the model.
// The mark goes beside the last step.
func FormatTimeline(rows []TimelineStep, mark string) string {
	const column = 44
	digits, width := 1, 0
	for _, row := range rows {
		digits = max(digits, len(strconv.Itoa(row.Step)))
		width = max(width, utf8.RuneCountInString(row.Call))
	}
	var text strings.Builder
	for i, row := range rows {
		next := 0
		if i > 0 {
			text.WriteByte('\n')
			next = rows[i-1].Step + 1
		}
		if row.Step > next {
			fmt.Fprintf(&text, "  … %d earlier steps not shown\n", row.Step-next)
		}
		changed := row.Changes
		if changed == "" {
			changed = "(no change)"
		}
		line := fmt.Sprintf("  %*d  ", digits, row.Step)
		if row.Step == 0 {
			line = "  " + strings.Repeat(" ", digits) + "  "
			row.Call = "start"
		}
		last := ""
		if i == len(rows)-1 && mark != "" {
			last = "   <-- " + mark
		}
		if width <= column {
			w := max(width, len("start"))
			if width == 0 {
				w = 0
				if row.Step == 0 {
					row.Call = "start:"
				}
			}
			line += row.Call + strings.Repeat(" ", max(0, w-utf8.RuneCountInString(row.Call)))
			if row.Call != "" {
				line += "  "
			}
			line += changed + last
		} else {
			line += row.Call + last + "\n" + strings.Repeat(" ", digits+8) + changed
		}
		text.WriteString(strings.TrimRight(line, " "))
	}
	return text.String()
}

func timelineText(s string, limit int) string {
	if len(s) <= limit {
		return s
	}
	for !utf8.RuneStart(s[limit]) {
		limit--
	}
	return s[:limit] + "…"
}
