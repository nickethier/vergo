package core_test

import (
	"fmt"
	"os"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/testutil"
)

const receiverSource = `package probe

import "unsafe"

type Code uint16
type Header struct { Epoch uint32; Key Code; Ready bool; Tag uint64 }

func (h *Header) KeyValue() Code { return h.Key }
func (h Header) ValueKey() Code { return h.Key }
func (h *Header) First() bool { return h.Key == 1 }
func (h *Header) High() bool { return h.Ready && h.Key == 32768 }
func (h *Header) Last() bool { return h.Key == 65535 }
func (h *Header) Allows() bool { return h.First() || h.High() || h.Last() }
func (h *Header) Twice() bool { h.First(); return h.First() || h.Allows() }

func (h *Header) Mutate() bool {
	h.Tag = 3
	return false
}
func (h *Header) Hidden() bool { return h.PassAddress() }
func (h *Header) Deep() bool { return h.Hidden() }
func (h *Header) Shared() bool { return h.Same(h) }
func (h *Header) Same(x *Header) bool { return h.Ready == x.Ready }
func (h *Header) Address() *Code { return &h.Key }
func (h *Header) PassAddress() bool { return readAddress(&h.Key) }
var lastAddress *Code
func readAddress(p *Code) bool { lastAddress = p; return *p == 0 }
func (h *Header) Nil() bool { return h == nil }
func (h *Header) Identity() bool { return &h.Tag == &h.Tag }
func (h *Header) PointerPhi() bool { p := h; if h.Ready { p = nil }; return p.Ready }
func (h *Header) Raw() bool { return *(*bool)(unsafe.Pointer(h)) }
func (h *Header) Indirect() bool { f := h.Allows; return f() }
func (h *Header) Interface() bool { return any(h) != nil }
func (h *Header) WithArg(_ uint32) bool { return true }
func (h *Header) WithPointer(_ *uint32) bool { return true }
func (h *Header) WholeRecord() bool { return (*h) == (Header{}) }

var another Header
func (h *Header) Global() bool { return another.Ready }
func (h *Header) DifferentReceiver() bool { return another.Allows() }
func (h *Header) Loop() bool { for h.Ready {} ; return true }
func (h *Header) CycleStart() bool { return h.CycleEnd() }
func (h *Header) CycleEnd() bool { return h.CycleStart() }

type Nested struct { Inner Header }
func (h *Nested) Read() bool { return h.Inner.Ready }
type Slice struct { Items []uint64 }
func (h *Slice) Read() bool { return len(h.Items) == 0 }
type Generic[T ~uint64] struct { Key T }
func (h *Generic[T]) Read() bool { return true }
`

func receiverFixture(t *testing.T) string {
	t.Helper()
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for name, src := range map[string]string{
		"go.mod":    testutil.GoMod("probe"),
		"header.go": receiverSource,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(src), 0600); err != nil {
			t.Fatal(err)
		}
	}
	return dir
}

func TestReadOnlyReceiverComposition(t *testing.T) {
	dir := receiverFixture(t)
	for _, arch := range []string{"386", "amd64"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			ps, err := core.LoadRoots(dir, ".", []string{"Header.KeyValue", "Header.ValueKey", "Header.Twice", "Nested.Read"})
			if err != nil {
				t.Fatal(err)
			}
			getter, value, root := ps[0], ps[1], ps[2]
			if got, err := core.Eval(ps[3], []core.Value{{Fields: []core.Value{fields(0, 0, 1, 0)}}}); err != nil || got[0].Word != 1 {
				t.Fatalf("nested read: %v %v", got, err)
			}
			if !getter.ReadOnlyReceiver || value.ReadOnlyReceiver || !root.ReadOnlyReceiver ||
				!slices.Equal(root.Inputs, getter.Inputs) || !slices.Equal(root.Results, []string{"bool"}) {
				t.Fatalf("wrong receiver or signature: %+v, %+v, %+v", getter, value, root)
			}
			if len(root.Callees) != 2 || root.Callees[0].Function != "Header.First" || root.Callees[1].Function != "Header.Allows" {
				t.Fatalf("wrong or duplicated callees: %+v", root.Callees)
			}
			for _, key := range []uint64{0, 1, 3, 32767, 32768, 65535} {
				for ready := uint64(0); ready < 2; ready++ {
					input := []core.Value{fields(999, key, ready, 123)}
					for _, p := range []*core.Program{getter, value} {
						got, err := core.Eval(p, input)
						if err != nil || len(got) != 1 || got[0].Word != key {
							t.Fatalf("key %d in %s: %v %v", key, p.Function, got, err)
						}
					}
					got, err := core.Eval(root, input)
					want := bitWord(key == 1 || key == 32768 && ready != 0 || key == 65535)
					if err != nil || len(got) != 1 || got[0].Word != want {
						t.Fatalf("key %d ready %d: %v %v", key, ready, got, err)
					}
				}
			}
			if _, err := core.Render(root, "auto"); err != nil {
				t.Fatal(err)
			}
		})
	}
}

func TestReadOnlyReceiverRejectsEffects(t *testing.T) {
	dir := receiverFixture(t)
	for method, want := range map[string]string{
		"Header.Hidden":            "read-only receiver call from (*probe.Header).Hidden to (*probe.Header).PassAddress",
		"Header.Deep":              "read-only receiver call from (*probe.Header).Deep to (*probe.Header).Hidden",
		"Header.Shared":            "something other than its own method",
		"Header.Address":           "field address escapes or aliases",
		"Header.PassAddress":       "field address escapes or aliases",
		"Header.Nil":               "unsupported receiver use",
		"Header.Identity":          "field address escapes or aliases",
		"Header.PointerPhi":        "unsupported receiver use",
		"Header.Raw":               "unsupported receiver use",
		"Header.Indirect":          "unsupported receiver use",
		"Header.Interface":         "unsupported receiver use",
		"Header.WithPointer":       "unsupported argument *uint32",
		"Header.Global":            "package variable another is not a known constant",
		"Header.DifferentReceiver": "unresolved argument",
		"Header.CycleStart":        "recursive or excessively deep read-only receiver call",
		"Generic.Read":             "non-generic named struct",
	} {
		t.Run(method, func(t *testing.T) {
			if _, err := core.LoadMemory(dir, ".", method); err == nil || !strings.Contains(err.Error(), want) {
				t.Fatalf("want %q, got %v", want, err)
			}
		})
	}

	report, err := core.Discover(dir, ".")
	if err != nil {
		t.Fatal(err)
	}
	symbols := map[string]core.DiscoveredSymbol{}
	for _, s := range report.Packages[0].Symbols {
		symbols[s.Selector] = s
	}
	if s := symbols["Header.Twice"]; s.Status != "candidate" || !s.ReadOnlyReceiver {
		t.Fatalf("composed method: %+v", s)
	}
	if s := symbols["Slice.Read"]; s.Status != "candidate" || !s.ReadOnlyReceiver {
		t.Fatalf("method that reads a slice field: %+v", s)
	}
	line := strings.Count(receiverSource[:strings.Index(receiverSource, "readAddress(&h.Key)")], "\n") + 1
	if s := symbols["Header.Mutate"]; s.Status != "candidate" || !s.WritableReceiver || s.ReadOnlyReceiver {
		t.Fatalf("writer returning a bool: %+v", s)
	}
	for _, method := range []string{"Header.Hidden", "Header.Deep"} {
		s := symbols[method]
		if s.Status != "blocked" || s.Blocker == nil || s.Blocker.Location == nil ||
			s.Blocker.Location.File != "header.go" || s.Blocker.Location.Line != line ||
			!strings.Contains(s.Blocker.Message, "field address escapes or aliases") {
			t.Fatalf("%s: expected a diagnostic at header.go:%d, got %+v", method, line, s.Blocker)
		}
	}
	if _, err := core.Load(dir, ".", "Header.Deep"); err == nil ||
		!strings.Contains(err.Error(), fmt.Sprintf("header.go:%d:", line)) ||
		!strings.Contains(err.Error(), "from (*probe.Header).Hidden to (*probe.Header).PassAddress") {
		t.Fatalf("missing transitive effect site: %v", err)
	}
}
