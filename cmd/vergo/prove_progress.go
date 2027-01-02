package main

import (
	"fmt"
	"io"
	"os"
	"slices"
	"strings"
	"sync"
	"time"

	"github.com/nickethier/vergo/internal/check"
)

// The tests replace these.
var (
	progressOut   io.Writer = os.Stderr
	progressQuiet           = 10 * time.Second // before the first line in a log
	progressEvery           = 30 * time.Second // between lines in a log
)

// ruleProgress writes results as they come in, and says what is still running
// while there are none. On a terminal that is one line that keeps changing. In
// a log it is a new line now and then.
type ruleProgress struct {
	mu       sync.Mutex
	results  io.Writer // nil if the results are only for the end
	start    time.Time
	terminal bool
	drawn    bool      // the terminal shows a status line
	next     time.Time // of the next line in a log
	building bool      // the library was explained
	stopped  chan struct{}
	finished sync.WaitGroup

	phase   string // what happens before any rule runs
	total   int
	done    int
	pkg     string // the last package named in the results
	gap     bool   // the last result ends with an empty line
	running []*ruleRun
}

// ruleRun is a rule that Lean is working on.
type ruleRun struct {
	name  string
	start time.Time // without the time that it waited for the library
	// step is the module that Lean checks, or check.LibraryStep.
	step    string
	waiting time.Time // since when it waits for the library
}

func startProgress(results io.Writer) *ruleProgress {
	now := time.Now()
	p := &ruleProgress{results: results, start: now, next: now.Add(progressQuiet), phase: "Loading the packages", stopped: make(chan struct{})}
	if f, ok := progressOut.(*os.File); ok {
		p.terminal = isTerminal(f) && os.Getenv("TERM") != "dumb"
	}
	p.finished.Go(func() {
		tick := time.NewTicker(min(time.Second, progressQuiet))
		defer tick.Stop()
		for {
			select {
			case <-p.stopped:
				return
			case now := <-tick.C:
				p.tick(now)
			}
		}
	})
	return p
}

// stop removes the status line. Nothing is written after it.
func (p *ruleProgress) stop() {
	close(p.stopped)
	p.finished.Wait()
	p.mu.Lock()
	defer p.mu.Unlock()
	p.clear()
}

func (p *ruleProgress) clear() {
	if p.drawn {
		fmt.Fprint(progressOut, "\r\033[K")
		p.drawn = false
	}
}

func (p *ruleProgress) tick(now time.Time) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if !p.building && libraryProgress.status() != "" {
		p.building = true
		p.clear()
		fmt.Fprintln(progressOut, libraryNote)
	}
	switch {
	case p.terminal:
		// A longer line could wrap, and then it cannot be cleared.
		line := []rune(p.status(now))
		if len(line) > 78 {
			line = append(line[:75], []rune("...")...)
		}
		fmt.Fprintf(progressOut, "\r\033[K%s", string(line))
		p.drawn = true
	case !now.Before(p.next):
		fmt.Fprintln(progressOut, p.status(now))
		p.next = now.Add(progressEvery)
	}
}

// libraryNote explains the longest wait of all, which otherwise looks as if
// Vergo hangs.
const libraryNote = "Building Vergo's proof library. New parts can take several minutes. To prebuild every part, run vergo setup -yes -all-libraries. It does not count towards the time limit of a rule."

func (p *ruleProgress) status(now time.Time) string {
	seconds := func(since time.Time) string { return shortDuration(now.Sub(since).Round(time.Second)) }
	library := libraryProgress.status()
	if len(p.running) == 0 {
		out := fmt.Sprintf("%s (%s)", p.phase, seconds(p.start))
		if library != "" {
			out += ". " + library
		}
		return out
	}
	var names []string
	waiting := 0
	for _, r := range p.running {
		if r.step == check.LibraryStep {
			waiting++
		} else {
			names = append(names, fmt.Sprintf("%s (%s)", r.name, seconds(r.start)))
		}
	}
	out := fmt.Sprintf("%d of %d done after %s", p.done, p.total, seconds(p.start))
	switch {
	case library != "":
		out += ". " + library
	case waiting != 0:
		out += ". Reading Vergo's proof library"
	}
	if len(names) != 0 {
		out += ". Proving " + strings.Join(names, ", ")
	}
	return out
}

func (p *ruleProgress) setPhase(phase string) {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.phase = phase
}

func (p *ruleProgress) setTotal(n int) {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.total = n
}

func (p *ruleProgress) begin(name string) *ruleRun {
	p.mu.Lock()
	defer p.mu.Unlock()
	r := &ruleRun{name: name, start: time.Now()}
	p.running = append(p.running, r)
	return r
}

func (p *ruleProgress) step(r *ruleRun, module string) {
	p.mu.Lock()
	defer p.mu.Unlock()
	if module == check.LibraryStep {
		r.waiting = time.Now()
	} else if r.step == check.LibraryStep {
		r.start = r.start.Add(time.Since(r.waiting))
	}
	r.step = module
}

func (p *ruleProgress) end(r *ruleRun) {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.running = slices.DeleteFunc(p.running, func(other *ruleRun) bool { return other == r })
}

// result adds one finished rule. Its text goes below the name of its package.
func (p *ruleProgress) result(pkg, text string) {
	p.mu.Lock()
	defer p.mu.Unlock()
	p.done++
	if p.results == nil {
		return
	}
	p.clear()
	if pkg != p.pkg {
		p.pkg = pkg
		text = pkg + "\n" + text
	}
	io.WriteString(p.results, text)
	p.gap = strings.HasSuffix(text, "\n\n")
	p.next = time.Now().Add(progressEvery)
}

// shortDuration writes 1m instead of 1m0s.
func shortDuration(d time.Duration) string {
	s := d.String()
	if strings.HasSuffix(s, "m0s") {
		s = strings.TrimSuffix(s, "0s")
	}
	if strings.HasSuffix(s, "h0m") {
		s = strings.TrimSuffix(s, "0m")
	}
	return s
}
