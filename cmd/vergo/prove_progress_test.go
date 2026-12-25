package main

import (
	"bytes"
	"os/exec"
	"strings"
	"sync"
	"testing"
	"time"

	"github.com/nickethier/vergo/internal/check"
)

// lockedBuffer can be written by the progress line while the test reads it.
type lockedBuffer struct {
	mu sync.Mutex
	b  bytes.Buffer
}

func (b *lockedBuffer) Write(p []byte) (int, error) {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.b.Write(p)
}

func (b *lockedBuffer) String() string {
	b.mu.Lock()
	defer b.mu.Unlock()
	return b.b.String()
}

func logProgress(t *testing.T) *lockedBuffer {
	t.Helper()
	out, quiet, every := progressOut, progressQuiet, progressEvery
	t.Cleanup(func() { progressOut, progressQuiet, progressEvery = out, quiet, every })
	log := &lockedBuffer{}
	progressOut, progressQuiet, progressEvery = log, time.Hour, 30*time.Second
	return log
}

func TestProgress(t *testing.T) {
	log := logProgress(t)
	var results bytes.Buffer
	p := startProgress(&results)
	after := func(d time.Duration) time.Time { return p.start.Add(d) }
	p.next = after(10 * time.Second)
	p.tick(after(9 * time.Second))
	p.tick(after(12 * time.Second))
	p.setTotal(3)
	slow, library := p.begin("RuleSlow"), p.begin("RuleLibrary")
	slow.start, library.start = after(2*time.Second), after(2*time.Second)
	p.step(slow, "Proof")
	p.step(library, check.LibraryStep)
	p.tick(after(20 * time.Second))
	p.tick(after(62 * time.Second))
	p.result("a", "  proved   RuleOne\n")
	p.result("a", "  proved   RuleTwo\n")
	p.end(slow)
	p.result("b", "  proved   RuleSlow\n")
	p.stop()
	const wantLog = "Loading the packages (12s)\n0 of 3 done after 1m2s. Proving RuleSlow (1m), RuleLibrary (waiting for Vergo's proof library)\n"
	if got := log.String(); got != wantLog {
		t.Errorf("got %q", got)
	}
	if got := results.String(); got != "a\n  proved   RuleOne\n  proved   RuleTwo\nb\n  proved   RuleSlow\n" {
		t.Errorf("got %q", got)
	}

	// On a terminal the line is replaced, and removed before a result.
	log = logProgress(t)
	p = startProgress(&results)
	p.terminal = true
	p.setPhase(strings.Repeat("long ", 30))
	p.tick(p.start)
	p.result("b", "")
	p.stop()
	if got := log.String(); !strings.HasPrefix(got, "\r\033[Klong long") || !strings.HasSuffix(got, "...\r\033[K") || len(got) > 90 {
		t.Errorf("got %q", got)
	}
}

func TestShortDuration(t *testing.T) {
	for d, want := range map[time.Duration]string{
		time.Minute: "1m", 90 * time.Second: "1m30s", 10 * time.Second: "10s", time.Hour: "1h", 70 * time.Minute: "1h10m", 0: "0s",
	} {
		if got := shortDuration(d); got != want {
			t.Errorf("%s: %s, want %s", d, got, want)
		}
	}
}

func TestVerifyTimeLimit(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	ruleModule(t)
	logProgress(t)
	moduleJSON(t, "invalid_arguments", "verify", "-timeout", "0s", "./...")
	var out bytes.Buffer
	err := run([]string{"verify", "-timeout", "1ms", "-run", "^Rule(Take|Held|False)$"}, &out)
	text := out.String()
	for _, want := range []string{
		"  unproved RuleTake\n", "when the limit of 1ms was over", "No failing input in ",
		"  blocked  RuleHeld\n", "  broken   RuleFalse\n", "\n\n0 proved, 1 broken, 1 unproved, 1 blocked (",
	} {
		if !strings.Contains(text, want) {
			t.Errorf("no %q", want)
		}
	}
	if err == nil || strings.Index(text, "RuleHeld") > strings.Index(text, "RuleTake") || strings.Contains(text, "\n\n\n") {
		t.Errorf("%v\n%s", err, text)
	}
}
