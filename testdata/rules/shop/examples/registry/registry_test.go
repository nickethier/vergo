package registry

import (
	"crypto/sha256"
	"errors"
	"strings"
	"sync"
	"unicode"
)

var errConflict, errCapDepth, errCapCount = errors.New("conflict"), errors.New("depth"), errors.New("count")

type node struct {
	parent, root string
	depth        int
	active       bool
}
type counts struct{ active, total int }
type Caps struct{ MaxDepth, MaxPerParent, MaxActive, MaxTotal int }
type TreeReg struct {
	mu     sync.Mutex
	caps   Caps
	nodes  map[string]node
	roots  map[string]counts
	active map[string]int
}

func NewTreeReg(c Caps) *TreeReg {
	return &TreeReg{caps: c, nodes: make(map[string]node), roots: make(map[string]counts), active: make(map[string]int)}
}
func (t *TreeReg) lineage(id string) (string, int) {
	if n, ok := t.nodes[id]; ok {
		return n.root, n.depth
	}
	return id, 0
}
func (t *TreeReg) put(id string, n node) {
	t.nodes[id] = n
	c := t.roots[n.root]
	c.total++
	if n.active {
		c.active++
		t.active[n.parent]++
	}
	t.roots[n.root] = c
}
func (t *TreeReg) remove(id string) {
	n := t.nodes[id]
	delete(t.nodes, id)
	c := t.roots[n.root]
	c.total--
	if n.active {
		c.active--
		if t.active[n.parent]--; t.active[n.parent] == 0 {
			delete(t.active, n.parent)
		}
	}
	t.roots[n.root] = c
}
func (t *TreeReg) Admit(parent, id string) error {
	t.mu.Lock()
	defer t.mu.Unlock()
	if n, ok := t.nodes[id]; ok {
		if n.parent != parent {
			return errConflict
		}
		return nil
	}
	root, depth := t.lineage(parent)
	depth++
	c := t.roots[root]
	switch {
	case t.caps.MaxDepth > 0 && depth > t.caps.MaxDepth:
		return errCapDepth
	case t.caps.MaxPerParent > 0 && t.active[parent] >= t.caps.MaxPerParent,
		t.caps.MaxActive > 0 && c.active >= t.caps.MaxActive,
		t.caps.MaxTotal > 0 && c.total >= t.caps.MaxTotal:
		return errCapCount
	}
	t.put(id, node{parent: parent, root: root, depth: depth, active: true})
	return nil
}
func (t *TreeReg) End(id string) {
	t.mu.Lock()
	defer t.mu.Unlock()
	if n, ok := t.nodes[id]; ok && n.active {
		t.remove(id)
		n.active = false
		t.put(id, n)
	}
}
func (t *TreeReg) Depth(id string) int {
	t.mu.Lock()
	defer t.mu.Unlock()
	_, d := t.lineage(id)
	return d
}
func (t *TreeReg) Root(id string) string {
	t.mu.Lock()
	defer t.mu.Unlock()
	r, _ := t.lineage(id)
	return r
}
func RuleTreeRegLifecycle(md, mp, ma, mt int, parent, id, other string) bool {
	if parent == "" || id == "" || parent == id {
		return true
	}
	t := NewTreeReg(Caps{md, mp, ma, mt})
	if t.Admit(parent, id) != nil || t.Depth(id) != 1 || t.Root(id) != parent {
		return false
	}
	if t.Admit(parent, id) != nil || (other != parent && t.Admit(other, id) != errConflict) {
		return false
	}
	t.End(id)
	t.End(id)
	return t.Depth(id) == 1
}

func DigestParts(parts [][]byte) [32]byte {
	h := sha256.New()
	for _, p := range parts {
		h.Write(p)
	}
	var sum [32]byte
	h.Sum(sum[:0])
	return sum
}
func RuleDigestDeterministic(a []byte) bool {
	return DigestParts([][]byte{a}) == DigestParts([][]byte{a})
}

var stop = map[string]bool{"the": true, "and": true, "of": true}

func SplitTerms(s string) []string {
	var out []string
	emit := func(rs []rune) {
		if tok := strings.ToLower(string(rs)); !stop[tok] {
			out = append(out, tok)
		}
	}
	runes, start := []rune(s), -1
	for i, r := range runes {
		if !unicode.IsLetter(r) && !unicode.IsDigit(r) {
			if start >= 0 {
				emit(runes[start:i])
				start = -1
			}
			continue
		}
		if start < 0 {
			start = i
		}
	}
	if start >= 0 {
		emit(runes[start:])
	}
	return out
}
func RuleSplitTermsClean(s string, i int) bool {
	toks := SplitTerms(s)
	return i < 0 || i >= len(toks) || (toks[i] != "" && !stop[toks[i]])
}

type Req struct{ Items []string }
type Client interface{ Send(Req) int }

func RunClient(c Client, items []string) int {
	if c == nil {
		return 0
	}
	return c.Send(Req{Items: items})
}

type noopClient struct{}

func (noopClient) Send(r Req) int             { return len(r.Items) }
func RuleRunClientNonNeg(items []string) bool { return RunClient(noopClient{}, items) >= 0 }
