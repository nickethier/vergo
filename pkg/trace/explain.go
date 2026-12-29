package trace

import (
	"context"
	"errors"
	"fmt"
	"path/filepath"
	"regexp"
	"slices"
	"strings"
	"unicode/utf8"

	"github.com/nickethier/vergo/pkg/internal/conformance"
	"github.com/nickethier/vergo/pkg/internal/quint"
	"github.com/nickethier/vergo/pkg/itf"
)

// eventIndent marks the lines of a generated check that hold one event each,
// so that an error of Quint can be traced back to the event.
const eventIndent = "        "

func eventLines(items []string) string {
	return "\n" + eventIndent + strings.Join(items, ",\n"+eventIndent) + "\n  "
}

var missingName = regexp.MustCompile(`Name '([^']+)' not found`)

// explainModelErrors says which event or definition Quint did not accept. Its
// own message points into a file that the user never sees.
func explainModelErrors(err error, source string, r Report) error {
	var found *quint.ModelErrors
	if !errors.As(err, &found) {
		return fmt.Errorf("trace: quint: %w", err)
	}
	spec := filepath.Base(r.Spec)
	lines := strings.Split(source, "\n")
	var out []string
	for _, m := range found.List {
		text := m.Text
		if strings.HasPrefix(text, "[QNT") {
			_, text, _ = strings.Cut(text, "] ")
		}
		text, _, _ = strings.Cut(text, "\n")
		name := ""
		if match := missingName.FindStringSubmatch(text); match != nil {
			name = match[1]
		}
		generated := filepath.Base(m.File) == "check.qnt" && m.Line >= 1 && m.Line <= len(lines)
		event, isEvent := "", false
		if generated {
			event, isEvent = strings.CutPrefix(lines[m.Line-1], eventIndent)
		}
		switch {
		case isEvent:
			event = strings.TrimSuffix(event, ",")
			if op, ok := strings.CutPrefix(event, "traceOp("); ok {
				event = strings.TrimSuffix(strings.SplitN(op, ", ", 4)[3], ")")
			}
			text = fmt.Sprintf("%s does not accept the recorded event %s: %s", spec, event, text)
			if name != "" {
				text += ". Check the spelling, and that type Event has it"
			}
		case generated && name != "":
			text = fmt.Sprintf("module %s in %s has to define %s", r.Module, spec, name)
		case !generated && m.File != "":
			text += fmt.Sprintf(" (%s:%d:%d)", filepath.Base(m.File), m.Line, m.Col)
		}
		if !slices.Contains(out, text) {
			out = append(out, text)
		}
	}
	const show = 5
	if len(out) > show {
		out = append(out[:show], fmt.Sprintf("… and %d more", len(out)-show))
	}
	return errors.New("trace: " + strings.Join(out, "\n"))
}

// maxReplayed bounds the time to compute the states of a long log again.
const maxReplayed = 1000

// explainUnsafe records the state of the model after each event. The last one
// is unsafe. The verdict does not depend on this second run of Quint.
func (r *Report) explainUnsafe(ctx context.Context, runner *quint.Runner, dir string, events []CausalEvent, note string) {
	r.failure = &conformance.Failure{Kind: conformance.FailUnsafe}
	var message strings.Builder
	if len(events) == 0 {
		fmt.Fprintf(&message, "The state that %s starts in is not safe, before any event.", filepath.Base(r.Spec))
	} else {
		last := events[len(events)-1]
		fmt.Fprintf(&message, "The %s of node %s makes safe in %s false. It is event %d of %d.", eventText(last), last.Node, filepath.Base(r.Spec), len(events), r.Ops)
		if note != "" {
			message.WriteString(" " + note)
		}
		message.WriteString("\n\nEither the code did something wrong, or the model is too strict.")
	}
	r.failure.Message = message.String()

	states, err := r.replayStates(ctx, runner, dir, events)
	if err != nil {
		r.failure.Message += "\n\nVergo could not show the steps: " + strings.TrimPrefix(err.Error(), "trace: ")
		return
	}
	calls := make([]string, len(events))
	for i, ev := range events {
		calls[i] = fmt.Sprintf("%s[%d] %s", ev.Node, ev.Seq, eventText(ev))
	}
	r.timeline = conformance.EventTimeline(states, calls)
}

func eventText(ev CausalEvent) string {
	text, _ := Q(ev.Event) // The check has rendered it before.
	return text
}

// replayStates returns the state before the events and after each of them.
func (r Report) replayStates(ctx context.Context, runner *quint.Runner, dir string, events []CausalEvent) ([]any, error) {
	if len(events) > maxReplayed {
		return nil, fmt.Errorf("there are more than %d", maxReplayed)
	}
	header, err := monitorHeader(dir, r.Spec, r.Module)
	if err != nil {
		return nil, err
	}
	var b strings.Builder
	b.WriteString(header)
	if err := writeEvents(&b, "vergo_events", "vergo_batches", events); err != nil {
		return nil, err
	}
	b.WriteString(`
  var vergo_state: State
  var vergo_next: int
  action init = all { vergo_state' = initial, vergo_next' = 0 }
  action step = all {
    vergo_next < vergo_batches.foldl(0, (n, batch) => n + batch.length()),
    vergo_state' = update(vergo_state, vergo_batches[vergo_next / 32][vergo_next % 32]),
    vergo_next' = vergo_next + 1,
  }
  val alive = safe(vergo_state)
}
`)
	sim, err := runCheck(ctx, runner, dir, b.String(), max(1, len(events)), r)
	if err != nil {
		return nil, err
	}
	if sim.Failure == nil {
		return nil, errors.New("a second run did not reach the unsafe state")
	}
	tr, err := itf.Parse(sim.Failure.ITF)
	if err != nil {
		return nil, err
	}
	if len(tr.States) != len(events)+1 {
		return nil, fmt.Errorf("a second run stopped after %d events", len(tr.States)-1)
	}
	states := make([]any, len(tr.States))
	for i, s := range tr.States {
		var ok bool
		if states[i], ok = s.Var("vergo_state"); !ok {
			return nil, errors.New("a second run has no state")
		}
	}
	return states, nil
}

// explainOrder lists the calls that fit no order, and the longest orders of
// them that the model allows.
func explainOrder(found *quint.ModelFailure, segments [][]Op, failing int, rendered map[int]string, linearized int) *conformance.Failure {
	calls := segments[failing]
	var b strings.Builder
	before := 0
	for _, segment := range segments[:failing] {
		before += len(segment)
	}
	switch before {
	case 0:
	case 1:
		b.WriteString("The call before this fits the model.")
	default:
		fmt.Fprintf(&b, "The %d calls before this fit the model.", before)
	}
	if len(calls) > 1 {
		if before > 0 {
			b.WriteByte(' ')
		}
		b.WriteString("Calls whose times overlap can take effect in any order.")
	}
	b.WriteString("\n\n")
	width := 0
	for _, op := range calls[:min(len(calls), maxDiagnosedOps)] {
		width = max(width, utf8.RuneCountInString(rendered[op.ID]))
	}
	for i, op := range calls {
		if i == maxDiagnosedOps {
			fmt.Fprintf(&b, "  … and %d more\n", len(calls)-i)
			break
		}
		fmt.Fprintf(&b, "  call %-3d %-*s   time %d to %d\n", op.ID, min(width, 60), rendered[op.ID], op.Invoke, op.Return)
	}
	b.WriteString("\n" + longestOrders(found, calls, linearized))
	b.WriteString("\n\nEither the code gave a wrong answer, or the model is too strict.")
	return &conformance.Failure{Kind: conformance.FailOrder, Message: strings.TrimLeft(b.String(), "\n")}
}

// longestOrders shows the states in which the search ended. All of them have
// the same number of calls behind them.
func longestOrders(found *quint.ModelFailure, calls []Op, linearized int) string {
	summary := fmt.Sprintf("The model allows at most %d of these %d calls in a row.", linearized, len(calls))
	if len(calls) == 1 {
		summary = "The model does not allow this call here."
	}
	if found == nil {
		return summary
	}
	tr, err := itf.Parse(found.ITF)
	if err != nil || len(tr.States) < 2 {
		return summary
	}
	v, _ := tr.States[len(tr.States)-2].Var("configs")
	configs, _ := v.(itf.Set)
	const show = 3
	for i, c := range configs.Elements {
		if i == show {
			summary += fmt.Sprintf("\n  … and %d more", len(configs.Elements)-i)
			break
		}
		config, _ := c.(map[string]any)
		doneIDs, _ := config["done"].(itf.Set)
		done := map[int]bool{}
		for _, id := range doneIDs.Elements {
			n, err := itf.Decode[int](id)
			if err != nil {
				return summary
			}
			done[n] = true
		}
		var past, next []int
		for _, op := range calls {
			switch {
			case done[op.ID]:
				past = append(past, op.ID)
			case !slices.ContainsFunc(calls, func(p Op) bool {
				return !done[p.ID] && (p.Return < op.Invoke || p.Invoke == op.Invoke && p.ID < op.ID)
			}):
				next = append(next, op.ID)
			}
		}
		when := "Before these calls"
		if len(past) > 0 {
			when = "After " + callNames(past)
			if len(past) > 1 {
				when += " in some order"
			}
		}
		state := itf.Format(config["st"])
		if len(state) > 300 {
			state = strings.ToValidUTF8(state[:300], "") + "…"
		}
		if len(calls) == 1 {
			summary += fmt.Sprintf(" The state before it is %s.", state)
			continue
		}
		summary += fmt.Sprintf("\n  %s, the state is %s. The next one would be %s, which the model does not allow.", when, state, strings.ReplaceAll(callNames(next), " and ", " or "))
	}
	return summary
}

func callNames(ids []int) string {
	names := make([]string, len(ids))
	for i, id := range ids {
		names[i] = fmt.Sprint(id)
	}
	if len(names) == 1 {
		return "call " + names[0]
	}
	last := len(names) - 1
	return "calls " + strings.Join(names[:last], ", ") + " and " + names[last]
}
