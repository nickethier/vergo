package main

import (
	"fmt"
	"regexp"

	"github.com/nickethier/vergo/internal/core"
)

const steadyClockAssumption = "While the program runs, the computer's clock is never turned back, so a later call of time.Now never returns an earlier time. It shows a time from 1970 to April 11, 2262, the last day that UnixNano can give. A proof with this assumption knows nothing else about what time.Now returns."

// firstNano and lastNano are the first and last time that UnixNano can give from
// 1970 on, as Vergo.Time.total counts.
const (
	firstNano = "62135596800000000000"
	lastNano  = "71358968836854775807"
)

// moreClocks is the number of calls of time.Now that a premise covers. A proof
// asks for each time whether it has a monotonic reading.
const moreClocks = 6

// clockReadings are the calls of time.Now that a premise is about.
type clockReadings struct {
	times    []string // Lean terms, spelled as in the model, in the order of a run
	compared bool     // The rule compares or subtracts times, which uses monotonic readings.
}

var comparedTimes = regexp.MustCompile(`Vergo\.Time\.(before|after|equal|compare|sub) `)

// clockTimes finds the calls of time.Now in a rule. Calls in a loop, or after one, are
// left out.
func clockTimes(p *core.Program, model string) clockReadings {
	m := timeStructure.FindStringSubmatch(model)
	if m == nil {
		return clockReadings{}
	}
	c := clockReadings{compared: comparedTimes.MatchString(model)}
	for _, key := range p.ClockKeys(moreClocks) {
		c.times = append(c.times, fmt.Sprintf("(%s.mk (Vergo.Time.answer %[2]s 0).«f_wall» (Vergo.Time.answer %[2]s 0).«f_ext» (Vergo.answerBits 64 %[2]s 2))", m[1], key))
	}
	return c
}

// premises says what steadyClockAssumption means for these times: neither the
// wall clock nor Compare, which prefers monotonic readings, puts a later call
// before an earlier one. One run may not reach all of the calls. The model has an
// answer for the others too, but nothing reads it, and it can be that of the call
// before.
func (c clockReadings) premises() []string {
	var out []string
	for i, t := range c.times {
		out = append(out, firstNano+" ≤ Vergo.Time.total "+t, "Vergo.Time.total "+t+" ≤ "+lastNano)
		if i > 0 {
			out = append(out, fmt.Sprintf("Vergo.Time.total %s ≤ Vergo.Time.total %s", c.times[i-1], t))
		}
		for _, before := range c.times[:i] {
			if !c.compared {
				break
			}
			out = append(out, fmt.Sprintf("Vergo.Time.compare %s %s ≤ 0", before, t))
		}
	}
	return out
}
