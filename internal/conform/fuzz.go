package conform

import (
	"context"
	"crypto/sha256"
	"encoding/json"
	"errors"
	"fmt"
	"math/big"
	"math/rand/v2"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"golang.org/x/tools/cover"
)

// Coverage is a search signal only. The ordinary Go and Lean runners
// independently execute the admitted batch for comparison and replay.
type FuzzReport struct {
	AdmissionSHA256 string        `json:"admission_sha256,omitempty"`
	Instrumentation string        `json:"instrumentation"`
	Limit           int           `json:"attempt_limit"`
	Budget          time.Duration `json:"budget_ns"`
	Build           time.Duration `json:"build_ns"`
	Elapsed         time.Duration `json:"exploration_ns"`
	TimedOut        bool          `json:"timed_out"`
	Executions      int           `json:"executions"`
	PerSecond       float64       `json:"executions_per_second"`
	Blocks          int           `json:"covered_blocks"`
	SeedCorpus      int           `json:"seed_corpus"`
	Growth          int           `json:"growth"`
	Corpus          []string      `json:"corpus_ids"`
	Artifact        string        `json:"artifact,omitempty"`
}

const MaxFuzzAttempts = 10000
const MaxFuzzTime = 5 * time.Minute

// Fuzz uses Go's cover instrumentation on the selected package. One process
// per input ensures block counts never include the preceding invocation.
func Fuzz(ctx context.Context, dir string, plan Plan, p *core.Program, opts GenerateOptions, admission string, report *FuzzReport) (Batch, error) {
	b := Batch{Discarded: map[string]int{}}
	budget := report.Budget
	*report = FuzzReport{Budget: budget, Limit: opts.Samples, Instrumentation: "go test -covermode=set"}
	if opts.Samples < 1 || opts.Samples > MaxFuzzAttempts || budget <= 0 || budget > MaxFuzzTime || len(plan.Inputs) == 0 || opts.Admit != nil || opts.MaxAttempts != 0 {
		return b, fmt.Errorf("invalid fuzz budget, admission or empty input signature")
	}
	if err := plan.ValidateProgram(p); err != nil {
		return b, err
	}
	n := min(12, opts.Samples)
	var seeds []Case
	var axes []axis
	if d := opts.Domain; d != nil {
		var err error
		axes, _, err = d.axes(plan)
		if err != nil {
			return b, err
		}
		guards, err := compileGuards(p, axes, d.Guards)
		if err != nil {
			return b, err
		}
		seeds = enumerate(axes, guards, n)
		if d.Admission != "" {
			if admission != "" {
				return b, errors.New("multiple fuzz admission modules")
			}
			admission = d.Admission
		}
	} else {
		seed, err := Generate(plan, GenerateOptions{Samples: n, Seed: opts.Seed})
		if err != nil {
			return b, err
		}
		seeds = seed.Cases
	}
	if admission != "" {
		report.AdmissionSHA256 = fmt.Sprintf("%x", sha256.Sum256([]byte(admission)))
	}
	tmp, err := os.MkdirTemp("", "vergo-coverage-*")
	if err != nil {
		return b, err
	}
	defer os.RemoveAll(tmp)
	start := time.Now()
	build, cancel := context.WithTimeout(ctx, MaxFuzzTime)
	binary, err := prepareNative(build, dir, tmp, plan, p.Package, func(pkg string) (string, error) { return nativeSource(pkg, plan, p) }, "-cover", "-covermode=set")
	cancel()
	report.Build = time.Since(start)
	if err != nil {
		return b, err
	}
	start = time.Now()
	defer func() {
		report.Elapsed = time.Since(start)
		report.Executions = len(b.Cases)
		if report.Elapsed > 0 {
			report.PerSecond = float64(report.Executions) / report.Elapsed.Seconds()
		}
	}()
	search, stop := context.WithTimeout(ctx, budget)
	defer stop()
	known := make(map[string]bool)
	blocks := make(map[blockKey]bool)
	var parents []Case
	rng := rand.New(rand.NewPCG(opts.Seed, GeneratorVersion))
	for b.Attempts < opts.Samples && search.Err() == nil {
		initial := b.Attempts == 0
		var pending []Case
		count := min(32, opts.Samples-b.Attempts)
		if initial {
			count = len(seeds)
		}
		for i := range count {
			var c Case
			if initial {
				c = seeds[i]
			} else {
				// Retry mutation from coverage winners, occasionally drawing a fresh
				// typed case to reach distant values and sparse admission regions.
				var parent *Case
				if len(parents) > 0 && i%8 != 7 {
					parent = &parents[rng.IntN(len(parents))]
				}
				c = mutate(plan, axes, parent, rng)
			}
			b.Attempts++
			key := strings.Join(c.Inputs, ",")
			if known[key] {
				b.Discarded["duplicate"]++
				continue
			}
			known[key] = true
			c.ID = strconv.Itoa(b.Attempts)
			if err := plan.ValidateCase(c); err != nil {
				return b, err
			}
			pending = append(pending, c)
		}
		if len(pending) == 0 {
			continue
		}
		var ok []bool
		if admission != "" {
			ok, err = Admission(search, admission, pending)
			if err != nil {
				if search.Err() != nil {
					break
				}
				return b, err
			}
		}
		for i, c := range pending {
			if ok != nil && !ok[i] {
				b.Discarded["admission"]++
				continue
			}
			if err := measure(search, binary, c, blocks); err != nil {
				if search.Err() != nil {
					break
				}
				return b, err
			}
			b.Cases = append(b.Cases, c)
			if len(blocks) > report.Blocks || len(parents) == 0 {
				parents = append(parents, c)
				report.Corpus = append(report.Corpus, c.ID)
				report.Blocks = len(blocks)
				if initial {
					report.SeedCorpus++
				} else {
					report.Growth++
				}
			}
		}
	}
	if ctx.Err() != nil {
		return b, ctx.Err()
	}
	report.TimedOut = search.Err() != nil
	if report.TimedOut {
		if pending := b.Attempts - len(b.Cases) - b.Discarded["duplicate"] - b.Discarded["admission"]; pending > 0 {
			b.Discarded["deadline"] = pending
		}
	}
	if len(b.Cases) == 0 {
		return b, fmt.Errorf("%w: no coverage observations before budget ended", ErrAttempts)
	}
	return b, nil
}

func mutate(p Plan, axes []axis, parent *Case, r *rand.Rand) Case {
	inputs := make([]string, len(p.Inputs))
	col := -1
	if parent != nil {
		copy(inputs, parent.Inputs)
		col = r.IntN(len(inputs))
	}
	for i, f := range p.Inputs {
		if col >= 0 && col != i {
			continue
		}
		var n *big.Int
		if parent == nil {
			n = new(big.Int).SetUint64(r.Uint64())
		} else {
			n = rank(inputs[i])
			switch r.IntN(3) {
			case 0:
				n.Add(n, big.NewInt(1))
			case 1:
				n.Sub(n, big.NewInt(1))
			default:
				n.Xor(n, new(big.Int).Lsh(big.NewInt(1), uint(r.IntN(f.Bits))))
			}
		}
		width := new(big.Int).Lsh(big.NewInt(1), uint(f.Bits))
		a := axis{field: f, lo: new(big.Int)}
		if f.Signed {
			a.lo.Neg(new(big.Int).Rsh(width, 1))
		}
		if axes != nil {
			a = axes[i]
			width.Sub(a.hi, a.lo).Add(width, big.NewInt(1))
		}
		n.Sub(n, a.lo).Mod(n, width).Add(n, a.lo)
		inputs[i] = a.value(n)
	}
	return Case{Version: Version, Inputs: inputs}
}

type blockKey struct {
	file                       string
	line, col, endLine, endCol int
}

func measure(ctx context.Context, binary *exec.Cmd, c Case, blocks map[blockKey]bool) error {
	data, err := json.Marshal([]Case{c})
	if err != nil {
		return err
	}
	if err := os.WriteFile(filepath.Join(binary.Dir, "inputs.json"), data, 0600); err != nil {
		return err
	}
	path := filepath.Join(binary.Dir, "blocks.out")
	if err := os.Remove(path); err != nil && !os.IsNotExist(err) {
		return err
	}
	args := append(slices.Clone(binary.Args[1:]), "-test.coverprofile="+path)
	cmd := exec.CommandContext(ctx, binary.Path, args...)
	cmd.Dir, cmd.Env, cmd.WaitDelay = binary.Dir, binary.Env, binary.WaitDelay
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("coverage case %s: %w", c.ID, err)
	}
	profiles, err := cover.ParseProfiles(path)
	if err != nil {
		return err
	}
	if len(profiles) == 0 {
		return errors.New("no package coverage profiles")
	}
	for _, profile := range profiles {
		for _, block := range profile.Blocks {
			if block.Count > 0 {
				blocks[blockKey{profile.FileName, block.StartLine, block.StartCol, block.EndLine, block.EndCol}] = true
			}
		}
	}
	return nil
}

// CorpusRecords selects the observations from the uninstrumented executions.
func (p Plan) CorpusRecords(cases []Case, lean, native []Observation, ids []string) ([]Record, error) {
	rows, err := p.join(cases, lean, native)
	if err != nil {
		return nil, err
	}
	records := make([]Record, len(ids))
	for i, id := range ids {
		if rows[id] == nil {
			return nil, fmt.Errorf("unknown or duplicate corpus id %q", id)
		}
		records[i] = *rows[id]
		delete(rows, id)
	}
	return records, nil
}
