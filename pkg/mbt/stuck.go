package mbt

import (
	"fmt"
	"os"
	"path/filepath"
	"reflect"
	"regexp"
	"runtime"
	"strings"
	"sync/atomic"
	"time"

	"github.com/nickethier/vergo/internal/conformance"
)

// stuckAfter is how long one step may take under vergo verify. Time in the
// bubble costs nothing, so a step that sleeps does not come close.
var stuckAfter = time.Minute

// watchSteps calls stuck if the replay that advances step makes no progress.
// It must start outside the bubble, where the clock is real. The result ends
// the watch.
func watchSteps(step *atomic.Int64, stuck func(step int, stacks string)) (stop func()) {
	done, limit := make(chan struct{}), stuckAfter
	go func() {
		last, since := step.Load(), time.Now()
		tick := time.NewTicker(limit / 20)
		defer tick.Stop()
		for {
			select {
			case <-done:
				return
			case <-tick.C:
			}
			if now := step.Load(); now != last {
				last, since = now, time.Now()
			} else if time.Since(since) > limit {
				buf := make([]byte, 1<<20)
				stuck(int(last), string(buf[:runtime.Stack(buf, true)]))
				return
			}
		}
	}()
	return func() { close(done) }
}

var goroutineLine = regexp.MustCompile(`^goroutine \d+ \[([^\]]*synctest bubble[^\]]*)\]:$`)

var harnessCall = regexp.MustCompile(`/pkg/mbt\.(replay|Bind\[|Dispatcher\.)`)

// explainStuck finds the goroutine that keeps the others waiting. The bubble
// only waits for goroutines that something outside it could wake up. Go marks
// the rest as durably blocked.
func explainStuck(stacks string) *conformance.Failure {
	f := &conformance.Failure{Kind: conformance.FailStuck, Message: fmt.Sprintf("This step did not end within %v. The code may loop forever, or wait for something outside the test.", stuckAfter)}
	for block := range strings.SplitSeq(stacks, "\n\n") {
		header, calls, _ := strings.Cut(block, "\n")
		m := goroutineLine.FindStringSubmatch(header)
		if m == nil || strings.Contains(m[1], "(durable)") || strings.HasPrefix(m[1], "synctest.") {
			continue
		}
		f.Where = stackCalls(calls)
		if strings.HasPrefix(m[1], "IO wait") {
			f.Message = fmt.Sprintf("This step did not end within %v, because a goroutine waits for the network. The test runs in a bubble with its own clock, and a step ends only when nothing in the bubble waits for something outside it.\n\n"+
				"If Reset starts a server that listens on a real address, start it once before mbt.Run instead, and clear its data in Reset. %s shows how.", stuckAfter, serversGuide)
		}
		break
	}
	if len(f.Where) > 0 {
		f.Message += "\n\nThe goroutine is here:"
	}
	return f
}

const serversGuide = "https://github.com/nickethier/vergo/blob/main/docs/quint-testing.md#databases-and-other-servers"

// stackCalls lists the calls of a goroutine outside the standard library,
// innermost first.
func stackCalls(calls string) []string {
	file, _ := runtime.FuncForPC(reflect.ValueOf(runtime.GC).Pointer()).FileLine(0)
	library := filepath.Dir(filepath.Dir(file)) + string(filepath.Separator)
	wd, _ := os.Getwd()
	var out []string
	lines := strings.Split(calls, "\n")
	for i := 0; i+1 < len(lines) && len(out) < 6; i += 2 {
		file, _, _ := strings.Cut(strings.TrimSpace(lines[i+1]), " +0x")
		if strings.HasPrefix(file, library) || harnessCall.MatchString(lines[i]) {
			continue
		}
		name, created := strings.CutPrefix(lines[i], "created by ")
		if created {
			name, _, _ = strings.Cut(name, " in goroutine ")
		} else if j := strings.LastIndex(name, "("); j > 0 {
			name = name[:j]
		}
		name = name[strings.LastIndex(name, "/")+1:]
		if created {
			name = "started by " + name
		}
		out = append(out, shortFile(wd, file)+" "+name)
	}
	return out
}

// endStuck reports a replay that never ends. No other way out is left, because
// Go cannot stop a goroutine.
func endStuck(report Report, seedFixed bool, test string, f *conformance.Failure) {
	report.Status, report.failure = "driver_error", f
	if err := emitMBTArtifact(test, report, nil, seedFixed); err != nil {
		fmt.Fprintln(os.Stderr, err)
	}
	os.Exit(1)
}
