package main

import (
	"fmt"
	"math/rand/v2"
	"os"
	"runtime/debug"
	"slices"
	"strings"
	"time"
)

// summary is what one or more rounds did.
type summary struct {
	seeds               []uint64
	generated, accepted int
	short               int            // accepted functions with less than three statements
	calls               map[string]int // compared, by evaluator
	unfinished          int
	notInLean           int            // models that Lean did not finish
	unread              []string       // why, for the first ones
	families            map[string]int // accepted functions that use each one
	combined            int            // accepted functions that use two or more
	findings            []*finding
	errs                []string
	time                time.Duration
}

// search compares generated functions, once or until the time is up. A round
// that fails is only noted. The report in the directory out, if there is one,
// is complete after each round.
func (h hunt) search(n int, limit time.Duration, out string) (*summary, error) {
	s := &summary{calls: map[string]int{}, families: map[string]int{}}
	c := newChecker()
	start := time.Now()
	for seed := h.seed; ; seed++ {
		s.seeds = append(s.seeds, seed)
		if err := protect(func() error { return h.round(c, seed, n, s) }); err != nil {
			s.errs = append(s.errs, fmt.Sprintf("seed %d: %v", seed, err))
		}
		s.time = time.Since(start)
		if limit > 0 {
			fmt.Fprintf(os.Stderr, "%s: seed %d done, %d accepted, %d kinds of wrong models\n", s.time.Round(time.Second), seed, s.accepted, len(s.kinds()))
		}
		if out != "" {
			if err := s.write(out); err != nil {
				return nil, err
			}
		}
		if s.time >= limit {
			return s, nil
		}
	}
}

// protect turns a panic of the tool or of Vergo into an error.
func protect(f func() error) (err error) {
	defer func() {
		if r := recover(); r != nil {
			err = fmt.Errorf("panic: %v\n%.1500s", r, debug.Stack())
		}
	}()
	return f()
}

func roundSources(seed uint64, n int) []string {
	srcs := make([]string, n)
	for i := range srcs {
		srcs[i] = generate(rand.New(rand.NewPCG(seed, uint64(i))), fmt.Sprintf("F%d", i))
	}
	return srcs
}

// round generates, repairs, compares and shrinks the functions of one seed.
func (h hunt) round(c *checker, seed uint64, n int, s *summary) error {
	h.seed = seed
	s.generated += n
	srcs, err := h.repair(c, roundSources(seed, n), rand.New(rand.NewPCG(seed, 1<<32)))
	if err != nil || len(srcs) == 0 {
		return err
	}
	for i := range srcs {
		srcs[i] = rename(srcs[i], fmt.Sprintf("F%d", i))
	}
	accepted := map[string]bool{}
	found := map[string]*finding{}
	var failed error
	for _, arch := range platforms {
		ms, err := h.compareSources(srcs, arch, comparison{routes: routes, leanOneOf: 2 * len(platforms) * len(routes)})
		if err != nil {
			failed = err
		}
		for _, m := range ms {
			s.count(m)
			accepted[m.function.Name] = accepted[m.function.Name] || m.refused == ""
		}
		for name, f := range differences(ms) {
			if found[name] == nil {
				found[name] = f
			}
		}
	}
	var fs []*finding
	for i, src := range srcs {
		name := fmt.Sprintf("F%d", i)
		if accepted[name] {
			s.countFunction(c, src)
		}
		if f := found[name]; f != nil {
			f.seed, f.src = seed, src
			fs = append(fs, f)
		}
	}
	s.findings = append(s.findings, fs...)
	if err := protect(func() error { return h.shrink(c, fs) }); err != nil {
		return fmt.Errorf("shrink: %w", err)
	}
	return failed
}

func (s *summary) count(m *model) {
	for by, n := range m.equal {
		s.calls[by] += n
	}
	for _, w := range m.wrong {
		s.calls[w.by]++
	}
	s.unfinished += m.endless
	if m.leanError != "" {
		s.notInLean++
		if len(s.unread) < 5 {
			s.unread = append(s.unread, fmt.Sprintf("seed %d, %s/%s %s: %s", s.seeds[len(s.seeds)-1], m.platform, m.route, m.function.Name, m.leanError))
		}
	}
}

func (s *summary) countFunction(c *checker, src string) {
	s.accepted++
	if c.size(src) < 3 {
		s.short++
	}
	used := map[string]bool{}
	for _, m := range familyComment.FindAllStringSubmatch(src, -1) {
		for f := range strings.SplitSeq(m[1], ",") {
			used[f] = true
		}
	}
	if len(used) > 1 {
		s.combined++
	}
	for f := range used {
		s.families[f]++
	}
}

// compareSources compares functions with the names F0, F1 and so on. If the
// tool fails, it goes on with each half, so that one function cannot hide the
// others. It returns the last error of a single function, and all models.
func (h hunt) compareSources(srcs []string, arch string, c comparison) ([]*model, error) {
	if len(srcs) == 0 {
		return nil, nil
	}
	var ms []*model
	err := protect(func() error {
		dir, err := h.tempDir()
		if err != nil {
			return err
		}
		defer h.remove(dir)
		if err := writePackage(dir, srcs); err != nil {
			return err
		}
		ms, err = h.compareOn(dir, arch, c)
		return err
	})
	if err == nil {
		return ms, nil
	}
	if len(srcs) == 1 {
		return nil, fmt.Errorf("%w\n%s", err, srcs[0])
	}
	half := len(srcs) / 2
	a, err1 := h.compareSources(srcs[:half], arch, c)
	b, err2 := h.compareSources(srcs[half:], arch, c)
	if err1 == nil {
		err1 = err2
	}
	return append(a, b...), err1
}

// kinds groups the findings that shrink to the same function.
func (s *summary) kinds() [][]*finding {
	var out [][]*finding
	at := map[string]int{}
	for _, f := range s.findings {
		k := f.shape()
		i, ok := at[k]
		if !ok {
			i = len(out)
			at[k] = i
			out = append(out, nil)
		}
		out[i] = append(out[i], f)
	}
	slices.SortStableFunc(out, func(a, b []*finding) int { return len(b) - len(a) })
	return out
}

func (s *summary) exitCode() int {
	switch {
	case len(s.findings) != 0:
		return 1
	case len(s.errs) != 0:
		return 2
	}
	return 0
}
