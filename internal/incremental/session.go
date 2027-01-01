package incremental

import (
	"crypto/sha256"
	"encoding/binary"
	"fmt"
	"path/filepath"
	"sync"

	"github.com/nickethier/vergo/internal/condition"
	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/logic"
)

// Session holds up to four independently regenerated, immutable plans in
// insertion order. Use its zero value and do not copy it after first use.
// Source graphs with different dependencies occupy separate entries, so
// editing an imported package leaves unrelated selections reusable. No
// checks, verdicts or tool processes are retained. Never load plans from disk.
type Session struct {
	mu      sync.Mutex
	entries [4]struct {
		key  analysisKey
		plan *condition.Plan
	}
	next int
}

type analysisKey [sha256.Size]byte

func (s *Session) lookup(k analysisKey) *condition.Plan {
	s.mu.Lock()
	defer s.mu.Unlock()
	for _, e := range s.entries {
		if e.plan != nil && e.key == k {
			return e.plan
		}
	}
	return nil
}

func (s *Session) store(k analysisKey, p *condition.Plan) {
	s.mu.Lock()
	defer s.mu.Unlock()
	for _, e := range s.entries {
		if e.plan != nil && e.key == k {
			return
		}
	}
	s.entries[s.next].key = k
	s.entries[s.next].plan = p
	s.next = (s.next + 1) % len(s.entries)
}

// CollectTest binds transitive test imports, toolchain, target, flags and
// file contents. Bind selection and ordered contract bytes separately.
// Policy and checker identities affect fresh checks, never analysis.
func snapshot(s Selection) (evidence.Manifest, analysisKey, error) {
	dir, err := filepath.Abs(s.Dir)
	if err != nil {
		return evidence.Manifest{}, analysisKey{}, err
	}
	m, err := evidence.CollectTest(s.Dir, s.Patterns[0], false)
	if err != nil {
		return evidence.Manifest{}, analysisKey{}, err
	}
	k, err := keyFor(s, dir, m)
	return m, k, err
}

func keyFor(s Selection, dir string, m evidence.Manifest) (analysisKey, error) {
	h := sha256.New()
	field := func(b []byte) {
		h.Write(binary.BigEndian.AppendUint64(nil, uint64(len(b))))
		h.Write(b)
	}
	field([]byte(dir))
	field([]byte(s.Dir))
	field([]byte(s.Patterns[0]))
	field([]byte(m.Digest))
	if s.Run == nil {
		field(nil)
	} else {
		field([]byte("run:" + s.Run.String()))
	}
	if len(s.Contracts) > logic.MaxItems {
		return analysisKey{}, logic.ErrLimit
	}
	budget := logic.MaxBytes
	for _, c := range s.Contracts {
		if c.Predicate == nil {
			return analysisKey{}, fmt.Errorf("%w: missing precondition", ErrInvalid)
		}
		b := c.Predicate.Bytes()
		budget -= len(c.Program) + len(c.Label) + len(b)
		if budget < 0 {
			return analysisKey{}, logic.ErrLimit
		}
		field([]byte(c.Program))
		field([]byte(c.Label))
		field(b)
	}
	return analysisKey(h.Sum(nil)), nil
}

func validateSnapshot(s Selection, before analysisKey) error {
	_, after, err := snapshot(s)
	if err != nil {
		return err
	}
	if before != after {
		return fmt.Errorf("%w: source inputs or selection changed during verification", ErrInvalid)
	}
	return nil
}
