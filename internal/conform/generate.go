package conform

import (
	"crypto/sha256"
	"errors"
	"fmt"
	"math"
	"math/rand/v2"
	"slices"
	"strconv"
)

// GeneratorVersion identifies the seed derivation, corpus, and draw order.
// Increment it whenever a fixed seed would produce different cases.
const GeneratorVersion = 1

var ErrAttempts = errors.New("conformance admission budget exhausted")

type GenerateOptions struct {
	Domain      *Domain // Alternate generation through GenerateDomain using the loaded program.
	Seed        uint64
	Samples     int
	MaxAttempts int // zero allows ten attempts per requested sample

	// Admit checks only the input domain. A nonempty reason filters this
	// candidate. An error aborts generation. Neither false results nor
	// model rejections belong here: both require actual execution.
	Admit func(Case) (reason string, err error)
}

type Batch struct {
	Cases     []Case
	Attempts  int
	Discarded map[string]int
}

// Generate returns the admitted prefix and accounting even on failure.
// IDs identify attempted cases so filtering never renumbers a replay.
func Generate(p Plan, opts GenerateOptions) (Batch, error) {
	b := Batch{Discarded: make(map[string]int)}
	if opts.Domain != nil {
		return b, errors.New("bounded inputs require GenerateDomain with the target program")
	}
	if opts.Samples <= 0 || opts.MaxAttempts < 0 {
		return b, errors.New("expected positive samples and nonnegative attempt budget")
	}
	if opts.MaxAttempts == 0 {
		if opts.Samples > math.MaxInt/10 {
			return b, errors.New("default attempt budget overflows int")
		}
		opts.MaxAttempts = 10 * opts.Samples
	}

	for _, f := range p.Inputs {
		if f.Type != "bool" && (f.Bits < 8 || f.Bits > 64) {
			return b, fmt.Errorf("%s: invalid generator width %d", f.Path, f.Bits)
		}
	}

	// No shared RNG or target ordinal: adding another target or scheduling
	// parallel runners cannot perturb this stream.
	key := fmt.Sprintf("vergo/%d/%d/%q/%q/%q/%q", GeneratorVersion, opts.Seed, p.Platform, p.Package, p.Function, p.Target)
	rng := rand.NewChaCha8(sha256.Sum256([]byte(key)))
	for len(b.Cases) < opts.Samples {
		if b.Attempts == opts.MaxAttempts {
			return b, fmt.Errorf("%w: admitted %d of %d requested after %d attempts", ErrAttempts, len(b.Cases), opts.Samples, b.Attempts)
		}
		inputs := make([]string, len(p.Inputs))
		for i, f := range p.Inputs {
			inputs[i] = draw(f, b.Attempts, i, rng)
		}
		b.Attempts++
		c := Case{Version: Version, ID: strconv.Itoa(b.Attempts), Inputs: inputs}
		if err := p.ValidateCase(c); err != nil {
			return b, fmt.Errorf("generated case %s: %w", c.ID, err)
		}
		if opts.Admit != nil {
			candidate := c
			candidate.Inputs = slices.Clone(inputs)
			reason, err := opts.Admit(candidate)
			if err != nil {
				return b, fmt.Errorf("admit case %s: %w", c.ID, err)
			}
			if reason != "" {
				b.Discarded[reason]++
				continue
			}
		}
		b.Cases = append(b.Cases, c)
	}
	return b, nil
}

// draw fronts the random stream with a boundary corpus. Alternating the
// second operand around one exercises equality and both strict comparisons
// (e.g. remaining vs requested) without incrementing MaxUint64.
func draw(f Field, row, col int, rng *rand.ChaCha8) string {
	if f.Type == "bool" {
		if row < 4 {
			return strconv.FormatBool(row>>(col%2)&1 != 0)
		}
		return strconv.FormatBool(rng.Uint64()&1 != 0)
	}
	high := uint64(1) << (f.Bits - 1)
	mask := ^uint64(0) >> (64 - f.Bits)
	odd := uint64(col % 2)
	edges := [...]uint64{0, 1, 1 - odd, 1 + odd, mask, mask - 1, high - 1, high, mask - odd, mask - 1 + odd}
	if f.Signed {
		// high is the sign bit, so high and mask encode MinInt and -1.
		edges[8], edges[9] = high+1, high-2
	}
	var word uint64
	if row < len(edges) {
		word = edges[row]
	} else {
		word = rng.Uint64() & mask
	}
	if f.Signed && word >= high {
		// Sign-extend the target word before printing the decimal value.
		return strconv.FormatInt(int64(word|^mask), 10)
	}
	return strconv.FormatUint(word, 10)
}
