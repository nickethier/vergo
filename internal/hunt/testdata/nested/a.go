package nested

import "maps"

func LocalShare(k string, a int) int {
	out := map[string]map[string]int{}
	in := map[string]int{"a": 1}
	out[k] = in
	in["a"] = a
	return out[k]["a"]
}
func LocalShareLoop(ks []string) int {
	out := map[string]map[string]int{}
	in := map[string]int{}
	for i, k := range ks {
		out[k] = in
		in[k] = i
	}
	n := 0
	for _, k := range ks {
		n += out[k][k] + len(out[k])
	}
	return n
}
func LocalPhi(k string, a int) int {
	out := map[string]map[string]int{}
	in, ok := out[k]
	if !ok {
		in = map[string]int{}
		out[k] = in
	}
	in["a"] = a
	return out[k]["a"]
}
func LocalStruct(k string, a int) int {
	type S struct{ m map[string]int }
	out := map[string]S{}
	in := map[string]int{"a": 1}
	out[k] = S{m: in}
	in["a"] = a
	return out[k].m["a"]
}
func LocalList(a int) int {
	in := map[string]int{"a": 1}
	out := []map[string]int{in, in}
	in["a"] = a
	return out[1]["a"]
}

func Grouped(ks []string) int {
	out := map[string]map[string]int{}
	for i, k := range ks {
		in, ok := out[k]
		if !ok {
			in = map[string]int{}
			out[k] = in
		}
		in["n"] += i
	}
	return len(out)*100 + out["a"]["n"]
}
func GroupedNil(ks []string, j string) int {
	out := map[string]map[string]int{}
	for i, k := range ks {
		if out[k] == nil {
			out[k] = map[string]int{}
		}
		out[k][j] += i
	}
	return len(out)*100 + out["a"][j]
}
func GroupedLate(ks []string) int {
	out := map[string]map[string]int{}
	for i, k := range ks {
		in := out[k]
		if in == nil {
			in = map[string]int{}
		}
		in["n"] += i
		out[k] = in
	}
	return len(out)*100 + out["a"]["n"]
}
func NilWrite(k, j string) int {
	out := map[string]map[string]int{"a": {}, "n": nil}
	out[k][j] = 1
	return len(out)
}
func TwoNames(k, j string, a int) int {
	out := map[string]map[string]int{"a": {}, "b": {}}
	x := out["a"]
	y := out["b"]
	z := out[k]
	if z == nil {
		return -1
	}
	x["p"] = a
	y["p"] = 2
	z["p"]++
	return x["p"]*100 + y["p"]*10 + len(out[k])
}
func Replaced(k string, a int) int {
	out := map[string]map[string]int{"a": {"p": 1}}
	x := out["a"]
	out[k] = map[string]int{"p": 7}
	x["p"] = a
	return out["a"]["p"]
}
func Deleted(k string, a int) int {
	out := map[string]map[string]int{"a": {"p": 1}}
	x := out["a"]
	delete(out, k)
	x["p"] = a
	return out["a"]["p"] + x["p"]
}
func DeleteInner(k, j string) int {
	out := map[string]map[string]int{"a": {"p": 1, "q": 2}, "n": nil}
	delete(out[k], j)
	return len(out)*10 + len(out[k])
}
func ClearInner(k string) int {
	out := map[string]map[string]int{"a": {"p": 1, "q": 2}, "n": nil}
	clear(out[k])
	return len(out)*10 + len(out[k])
}
func BeforeLoop(ks []string) int {
	out := map[string]map[string]int{"a": {}}
	x := out["a"]
	for _, k := range ks {
		x[k]++
	}
	return len(out["a"])
}
func MadeBeforeLoop(ks []string) int {
	out := map[string]map[string]int{}
	x := map[string]int{}
	for _, k := range ks {
		x[k]++
	}
	out["a"] = x
	return len(out["a"])
}
func RangeAfter(ks []string) int {
	out := map[string]map[string]int{}
	for i, k := range ks {
		if out[k] == nil {
			out[k] = map[string]int{}
		}
		out[k]["n"] = i
	}
	n := 0
	for _, in := range out {
		n += in["n"]
	}
	return n
}
func RangeDuring(ks []string) int {
	out := map[string]map[string]int{"a": {}, "b": {}}
	for _, in := range out {
		in["n"]++
	}
	return out["a"]["n"]
}
func StoreTwice(k, j string, a int) int {
	out := map[string]map[string]int{}
	x := map[string]int{}
	out[k] = x
	out[j] = x
	x["p"] = a
	return out[j]["p"] + out[k]["p"]
}
func CopyEntry(k, j string, a int) int {
	out := map[string]map[string]int{"a": {}}
	out[k] = out["a"]
	out["a"]["p"] = a
	return out[k]["p"]
}
func SameEntry(k string, a int) int {
	out := map[string]map[string]int{"a": {}}
	x := out[k]
	out[k] = x
	out["a"]["p"] = a
	return out["a"]["p"]*10 + len(out)
}
func TwoOuters(k string, a int) int {
	out := map[string]map[string]int{}
	other := map[string]map[string]int{}
	x := map[string]int{}
	out[k] = x
	other[k] = x
	out[k]["p"] = a
	return other[k]["p"]
}
func SetsIn(ks []string, js []string) int {
	seen := map[string]map[string]bool{}
	for i, k := range ks {
		if i >= len(js) {
			break
		}
		if seen[k] == nil {
			seen[k] = make(map[string]bool)
		}
		seen[k][js[i]] = true
	}
	return len(seen)
}
func AfterStore(a, b int) int {
	out := map[string]map[string]int{}
	x := map[string]int{"p": a}
	out["a"] = x
	x["q"] = b
	delete(x, "p")
	return len(out["a"])*100 + x["q"] + out["a"]["p"]
}
func ReadBefore(a int) int {
	out := map[string]map[string]int{"a": {"p": 1}}
	n := out["a"]["p"]
	out["a"]["p"] = a
	return n*10 + out["a"]["p"]
}
func Returned(ks []string) map[string]map[string]int {
	out := map[string]map[string]int{}
	for i, k := range ks {
		if out[k] == nil {
			out[k] = map[string]int{}
		}
		out[k]["n"] = i
	}
	return out
}
func ReturnedUse(ks []string, j string) int {
	out := Returned(ks)
	if out["a"] == nil {
		return -1
	}
	out["a"][j] = 9
	return len(out["a"]) + Returned(ks)["a"][j]
}
func Swapped(a, b int) int {
	out := map[string]map[string]int{"a": {"p": a}, "b": {"p": b}}
	out["a"], out["b"] = out["b"], out["a"]
	out["a"]["p"]++
	return out["a"]["p"]*10 + out["b"]["p"]
}

func total(m map[string]map[string]int) int {
	n := 0
	for _, in := range m {
		for _, v := range in {
			n += v
		}
	}
	return n
}
func at(m map[string]int, k string) int { return m[k] }

func BuildAndTotal(ks []string) int {
	out := Returned(ks)
	return total(out) + at(out["a"], "n")
}
func PassInner(k string, a int) int {
	out := map[string]map[string]int{"a": {}}
	x := out["a"]
	x["p"] = a
	n := at(x, "p")
	x["p"]++
	return n*100 + at(x, "p") + at(out[k], "p") + total(out)
}

type Table struct {
	rows map[string]map[string]int
	n    int
}

func NewTable() *Table { return &Table{rows: map[string]map[string]int{}} }
func (t *Table) Add(a, b string, n int) {
	row, ok := t.rows[a]
	if !ok {
		row = make(map[string]int)
		t.rows[a] = row
	}
	row[b] += n
	t.n++
}
func (t *Table) Get(a, b string) int { return t.rows[a][b] }
func (t *Table) Drop(a, b string) {
	delete(t.rows[a], b)
	if len(t.rows[a]) == 0 {
		delete(t.rows, a)
	}
}
func (t *Table) Row(a string) map[string]int { return t.rows[a] }
func (t *Table) Reset(a string)              { t.rows[a] = map[string]int{} }
func TableAdd(a, b, c string, n int) int {
	t := NewTable()
	t.Add(a, b, n)
	t.Add(a, c, 1)
	t.Add("x", b, 2)
	return t.Get(a, b)*100 + t.Get("x", c)*10 + len(t.rows)
}
func TableDrop(a, b, c string, n int) int {
	t := NewTable()
	t.Add(a, b, n)
	t.Add(a, c, 1)
	t.Drop("x", "y")
	t.Drop(a, b)
	return t.Get(a, c)*100 + len(t.rows)*10 + t.n
}
func TableRow(a, b string, n int) int {
	t := NewTable()
	r := t.Row(a)
	t.Add(a, b, n)
	return len(r)
}
func TableStale(a, b string, n int) int {
	t := NewTable()
	t.Add("x", "y", 1)
	r := t.rows["x"]
	t.Add(a, b, n)
	r["z"] = 4
	return t.Get("x", "z")*100 + len(r)
}
func TableReset(a, b string, n int) int {
	t := NewTable()
	t.Add("x", "y", 1)
	r := t.rows["x"]
	t.Reset(a)
	r["y"] = n
	return t.Get("x", "y")
}
func TableOrder(a string, n int) int {
	t := NewTable()
	t.Add("x", "y", 1)
	r := t.rows["x"]
	f := func() int { t.Add("x", "y", n); return 1 }
	return r["y"]*10 + f()
}
func TableNil(a, b string) int {
	var t Table
	t.Add(a, b, 1)
	return t.n
}
func Ranged(ks []string, k string) int {
	t := NewTable()
	for i, s := range ks {
		t.Add(s, k, i)
	}
	n := 0
	for _, row := range t.rows {
		n += row[k]
	}
	return n*10 + total(t.rows)
}

func CopyRow(m map[string]int, k string, a int) int {
	out := map[string]map[string]int{}
	row := map[string]int{}
	maps.Copy(row, m)
	out[k] = row
	row["p"] = a
	return out[k]["p"] + len(row) + len(m)*100
}
func CopyRowLate(m map[string]int, k string, a int) int {
	out := map[string]map[string]int{}
	row := map[string]int{}
	out[k] = row
	maps.Copy(row, m)
	return len(out[k])
}
func CloneOuter(k string, a int) int {
	out := map[string]map[string]int{"a": {"p": 1}}
	c := maps.Clone(out)
	out["a"]["p"] = a
	return c["a"]["p"]
}
func CloneInner(k string, a int) int {
	out := map[string]map[string]int{"a": {"p": 1}}
	c := maps.Clone(out["a"])
	out["a"]["p"] = a
	return c["p"]*10 + out["a"]["p"]
}
func ValuesOuter(a int) int {
	out := map[string]map[string]int{"a": {"p": 1}}
	n := 0
	for v := range maps.Values(out) {
		v["p"] = a
		n += out["a"]["p"]
	}
	return n
}
