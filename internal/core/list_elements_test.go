package core_test

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/nickethier/vergo/internal/core"
)

// The model of a read outside a slice needs a value for each field of the
// element, also for a field that is itself a slice of structs.
func TestElementsWithLists(t *testing.T) {
	dir := t.TempDir()
	t.Setenv("GOWORK", "off")
	for name, text := range map[string]string{
		"go.mod": "module example.org/orders\n\ngo 1.26\n",
		"orders.go": `package orders

type Line struct{ Count int }

type Order struct {
	ID    int
	Lines []Line
	Notes []string
	Paid  []bool
}

func Less(orders []Order, i, j int) bool { return orders[i].ID < orders[j].ID }
`,
	} {
		if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0644); err != nil {
			t.Fatal(err)
		}
	}
	p, model := replayModel(t, evalLoad(t, dir, ".", "Less"))
	order := func(id uint64) core.Value {
		return core.Value{Fields: []core.Value{{Word: id}, {Fields: []core.Value{{Fields: []core.Value{{Word: 3}}}}}, {}, {}}}
	}
	orders := core.Value{Fields: []core.Value{order(2), order(1)}}
	var probes strings.Builder
	for _, tc := range []struct {
		i, j          uint64
		index, output string
		word          uint64
	}{{0, 1, "0 1", "(.done false)", 0}, {1, 0, "1 0", "(.done true)", 1}, {0, 2, "0 2", ".panic", 0}} {
		got, err := core.Execute(p, []core.Value{orders, {Word: tc.i}, {Word: tc.j}})
		if err != nil {
			t.Fatal(err)
		}
		if tc.output == ".panic" {
			if got.Status != core.Panicked {
				t.Fatalf("%s: got %+v, want a panic", tc.index, got)
			}
		} else if got.Status != core.Returned || got.Results[0].Word != tc.word {
			t.Fatalf("%s: got %+v", tc.index, got)
		}
		oracleExample(&probes, "[⟨2,[⟨3⟩],[],[]⟩,⟨1,[⟨3⟩],[],[]⟩] "+tc.index, tc.output)
	}
	checkOracleLean(t, model, probes.String())
}
