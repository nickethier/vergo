package core_test

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"slices"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/core"
)

func sliceFixture(t *testing.T) string {
	t.Helper()
	dir := receiverFixture(t)
	const source = `package probe
type Ticket uint64
type Alias = Ticket
type Queue []Alias
func (q Queue) Count() int { return len(q) }
func (q Queue) Earlier(i,j int) bool { return q[i]<q[j] }
func (q Queue) Exchange(i,j int) { q[i],q[j] = q[j],q[i] }
func Exchange(q []Ticket,i,j int){ tmp:=q[i]; q[i]=q[j]; q[j]=tmp }
func Sequential(q Queue,i,j int){ q[i]=q[j]; q[j]=q[i] }
func Late(q Queue,i,j int){ tmp:=q[i]; q[i]=0; q[i]=q[j]; q[j]=tmp }
func Bad(q Queue,i,j int){ if i!=j { q[i]=q[j] } }
func Two(q,r Queue,i int){ q[i]=r[i] }
func Resize(q Queue) Queue { return append(q[:0],1) }
func Escape(q Queue,i int) *Ticket { q[i] = 0; return &q[i] }
type Small []uint32
func (s Small) Count() int {return len(s)}
type Links []**Ticket
func (s Links) Count() int {return len(s)}
`
	if err := os.WriteFile(filepath.Join(dir, "queue.go"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	return dir
}

func TestDirectStoreBoundary(t *testing.T) {
	dir := sliceFixture(t)
	for _, name := range []string{"Late", "Bad", "Two", "Escape", "Links.Count"} {
		_, err := core.Load(dir, ".", name)
		if err == nil {
			t.Fatalf("accepted %s", name)
		}
		if name == "Late" && (!strings.Contains(err.Error(), "queue.go:") || !strings.Contains(err.Error(), "after first write")) {
			t.Errorf("missing late access diagnostic: %v", err)
		}
	}
	small := evalLoad(t, dir, ".", "Small.Count")
	if !slices.Equal(small.Inputs, []string{"[]uint32"}) {
		t.Fatalf("lost named slice element width: %v", small.Inputs)
	}
	checkEval(t, small, []core.Value{{Slice: []uint64{1, 2}}}, nil, 2)
	p, err := core.Load(dir, ".", "Queue.Exchange")
	if err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(p)
	if err != nil {
		t.Fatal(err)
	}
	for name, change := range map[string]func(*core.Node){
		"missing bounds": func(n *core.Node) { n.Checks = n.Checks[1:] },
		"stale memory":   func(n *core.Node) { n.Checks[len(n.Checks)-1].Args[0] = n.Checks[0].Args[0] },
		"lost write":     func(n *core.Node) { n.Values[0] = n.Values[0].Args[0] },
		"hidden stores":  func(n *core.Node) { n.Checks = nil },
		"late access":    func(n *core.Node) { n.Checks[0].Args[1].ID = 1; n.Checks[3].Args[2].Args[1].ID = 1 },
	} {
		t.Run(name, func(t *testing.T) {
			var q core.Program
			if err := json.Unmarshal(data, &q); err != nil {
				t.Fatal(err)
			}
			if err := core.Validate(&q); err != nil {
				t.Fatal(err)
			}
			change(q.Entry)
			if core.Validate(&q) == nil {
				t.Fatal("accepted corrupted memory history")
			}
		})
	}
}

func TestNamedSlice(t *testing.T) {
	dir := sliceFixture(t)
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			programs, err := core.LoadRoots(dir, ".", []string{"Queue.Count", "Queue.Earlier", "Queue.Exchange", "Exchange", "Sequential"})
			if err != nil {
				t.Fatal(err)
			}
			for _, p := range programs {
				t.Run(p.Function, func(t *testing.T) {
					model, err := core.Render(p, "auto")
					if err != nil {
						t.Fatal(err)
					}
					var tests strings.Builder
					for _, xs := range [][]uint64{nil, {}, {7}, {7, 7}, {0, 1 << 63, ^uint64(0)}} {
						for _, pair := range [][2]int{{0, 0}, {0, 1}, {1, 0}, {0, 2}, {-1, 0}, {0, len(xs)}} {
							i, j := pair[0], pair[1]
							args := []core.Value{{Slice: xs}}
							call := leanNumbers(xs)
							valid := i >= 0 && i < len(xs) && j >= 0 && j < len(xs)
							if len(p.Inputs) > 1 {
								args = append(args, core.Value{Word: uint64(i)}, core.Value{Word: uint64(j)})
								call += fmt.Sprintf(" (%d) (%d)", i, j)
							} else {
								valid = true
							}
							want := "none"
							var word uint64
							var result []uint64
							if valid {
								switch p.Function {
								case "Queue.Count":
									word = uint64(len(xs))
									want = fmt.Sprintf("some %d", word)
								case "Queue.Earlier":
									word = bitWord(xs[i] < xs[j])
									want = fmt.Sprintf("some %t", word == 1)
								default:
									result = slices.Clone(xs)
									if p.Function == "Sequential" {
										result[i] = result[j]
										result[j] = result[i]
									} else {
										result[i], result[j] = result[j], result[i]
									}
									want = "some " + leanNumbers(result)
								}
							}
							got, err := core.Eval(p, args)
							if valid && (err != nil || len(got) != 1 || got[0].Word != word || !slices.Equal(got[0].Slice, result)) || !valid && !errors.Is(err, core.ErrInvalid) {
								t.Fatalf("%s: got %v %v want %s", call, got, err, want)
							}
							fmt.Fprintf(&tests, "\n#guard implementation %s == %s\n#guard interpreted %s == %s\n", call, want, call, want)
							if len(p.Inputs) == 1 {
								break
							}
						}
					}
					if _, err := exec.LookPath("lean"); err != nil {
						return
					}
					if _, out, err := check.Run(model + tests.String() + pageOracleAudit); err != nil {
						t.Fatalf("%v %.800s", err, out)
					}
					if arch == "amd64" && p.Function == "Sequential" {
						checkStaleLoad(t, p, model, tests.String())
					}
				})
			}
		})
	}
}

// A consistent stale read in both translations can survive agreement.
func checkStaleLoad(t *testing.T, p *core.Program, model, tests string) {
	t.Helper()
	load := p.Entry.Values[0].Args[2]
	if load.Op != "read" || load.Args[0].Op != "store" {
		t.Fatal("expected load from updated slice")
	}
	for _, c := range p.Entry.Checks {
		if c.Op == "read" && c.Args[0] == load.Args[0].Args[0] && c.Args[1] == load.Args[1] {
			p.Entry.Values[0].Args[2] = c
			break
		}
	}
	shared, err := core.Render(p, "auto")
	if err != nil {
		t.Fatal(err)
	}
	const marker = "-- Agreement certificate"
	direct, _, ok := strings.Cut(model, marker)
	_, quoted, found := strings.Cut(shared, marker)
	if !ok || !found || shared == model {
		t.Fatal("missing distinct translations")
	}
	if _, out, err := check.Run(direct + quoted + pageOracleAudit); err == nil || !strings.Contains(out, "unsolved goals") {
		t.Fatalf("agreement: %v %.500s", err, out)
	}
	if _, out, err := check.Run(shared + pageOracleAudit); err != nil {
		t.Fatalf("shared agreement: %v %.500s", err, out)
	}
	if _, out, err := check.Run(shared + tests + pageOracleAudit); err == nil || !strings.Contains(out, "did not evaluate to") {
		t.Fatalf("missed shared error: %v %.500s", err, out)
	}
}

// Exercise non-leading windows and repeated scalar types without giving the
// renderer a fixture-specific signature. Neither a mixed slice result nor an extra
// input window belongs to this adapter.
func TestSliceResultComposition(t *testing.T) {
	dir := sliceFixture(t)
	const source = `package probe
func Lookup(i int,q Queue,flag bool) (Ticket,int,bool,Ticket) {return q[i],i,flag,q[i]}
func EscapeSlice(q Queue) Queue{return q}
func Mixed(q Queue) (Queue,int){return q,len(q)}
func Multiple(a,b Queue,i int) bool{return a[i]==b[i]}
`
	if err := os.WriteFile(filepath.Join(dir, "read.go"), []byte(source), 0600); err != nil {
		t.Fatal(err)
	}
	for name, accepted := range map[string]bool{"Mixed": true, "Multiple": false} {
		p, err := core.Load(dir, ".", name)
		if err == nil {
			_, err = core.Render(p, "auto")
		}
		if (err == nil) != accepted {
			t.Fatalf("%s: got %v", name, err)
		}
	}
	for _, arch := range []string{"amd64", "386"} {
		t.Run(arch, func(t *testing.T) {
			t.Setenv("GOARCH", arch)
			borrow, err := core.Load(dir, ".", "EscapeSlice")
			if err != nil {
				t.Fatal(err)
			}
			if _, err := core.Render(borrow, "auto"); err != nil {
				t.Fatal(err)
			}
			backing := []uint64{7, 9}
			out, err := core.Eval(borrow, []core.Value{{Slice: backing[:1]}})
			if err != nil || len(out) != 1 || out[0].Word != 1 || len(out[0].Fields) != 1 || out[0].Fields[0].Word != 0 ||
				len(out[0].Slice) != 1 || cap(out[0].Slice) != 2 || &out[0].Slice[0] != &backing[0] {
				t.Fatalf("borrowed result lost its origin or window: %v, %v", out, err)
			}
			p, err := core.Load(dir, ".", "Lookup")
			if err != nil {
				t.Fatal(err)
			}
			model, abi, err := core.RenderWithInterface(p, "auto")
			if err != nil {
				t.Fatal(err)
			}
			if !abi.MayPanic || abi.MayExhaust || len(abi.Results) != 4 || abi.Binders[1].Value.Element == nil {
				t.Fatalf("incorrect boundary: %+v", abi)
			}
			args := []core.Value{{Word: 1}, {Slice: []uint64{0, 7}}, {Word: 1}}
			got, err := core.Eval(p, args)
			if err != nil || len(got) != 4 || got[0].Word != 7 || got[1].Word != 1 || got[2].Word != 1 || got[3].Word != 7 {
				t.Fatalf("got %v, %v", got, err)
			}
			args[0].Word = ^uint64(0)
			if _, err := core.Eval(p, args); !errors.Is(err, core.ErrInvalid) {
				t.Fatalf("negative index: %v", err)
			}
			if _, err := exec.LookPath("lean"); err != nil {
				return
			}
			const checks = `
#guard implementation 1 [0,7] true == some (7,1,true,7)
#guard interpreted 1 [0,7] true == some (7,1,true,7)
#guard implementation (-1) [0,7] false == none
#guard interpreted (-1) [0,7] false == none
`
			if _, out, err := check.Run(model + checks + pageOracleAudit); err != nil {
				t.Fatalf("%v %.800s", err, out)
			}
		})
	}
}
