package variables

import (
	_ "embed"
	"slices"
	"strconv"
)

// Something other than its declaration can set every variable below, or Vergo
// cannot tell what the declaration sets.

var written = map[string]int{"a": 1}

func Write()                   { written["a"] = 9 }
func ReadWritten(s string) int { return written[s] }

var deleted = map[string]int{"a": 1}

func Delete()                  { delete(deleted, "a") }
func ReadDeleted(s string) int { return deleted[s] }

var cleared = map[string]int{"a": 1}

func Clear()                   { clear(cleared) }
func ReadCleared(s string) int { return cleared[s] }

var replaced = map[string]int{"a": 1}

func Replace()                  { replaced = nil }
func ReadReplaced(s string) int { return replaced[s] }

var started = map[string]int{"a": 1}

func init() { started["a"] = 9 }

func ReadStarted(s string) int { return started[s] }

var returned = []int{1, 2}

func Return() []int          { return returned }
func Overwrite()             { Return()[0] = 9 }
func ReadReturned(i int) int { return returned[i] }

var sorted = []int{2, 1}

func Sort()                { slices.Sort(sorted) }
func ReadSorted(i int) int { return sorted[i] }

var copied = []int{1, 2}

func Copy()                { copy(copied, []int{9}) }
func ReadCopied(i int) int { return copied[i] }

var appended = append([]int{}, 1, 2)[:1]

func Append()                { _ = append(appended, 9) }
func ReadAppended(i int) int { return appended[i] }

var aliased = []int{1, 2}

func Alias() {
	xs := aliased
	xs[0] = 9
}
func ReadAliased(i int) int { return aliased[i] }

var nested = map[string][]int{"a": {1}}

func Nest()                   { nested["a"][0] = 9 }
func ReadNested(s string) int { return nested[s][0] }

type tally struct{ n int }

func (t *tally) add() { t.n++ }

var counted tally

func Count()           { counted.add() }
func ReadCounted() int { return counted.n }

var backing = [2]int{1, 2}
var shared = backing[:]

func Share()                { shared[0] = 9 }
func ReadBacking(i int) int { return backing[i&1] }
func ReadShared(i int) int  { return shared[i] }

// A linker flag can set version, and the embed directive sets license.
var version string

func ReadVersion() string { return version }

//go:embed go.mod
var license string

func ReadLicense() string { return license }

var computed = map[string]int{"a": len(strconv.Itoa(12))}

func ReadComputed(s string) int { return computed[s] }

var ratios = map[float64]int{0.5: 2}

func ReadRatio(x float64) int { return ratios[x] }

var long = [1025]int{1024: 1}

func ReadLong(i int) int { return long[i] }

var grid = [2][2]int{{1, 2}, {3, 4}}

func ReadGrid(i, j int) int { return grid[i][j] }

// Every reads a map in an order that Go does not fix.
func Every() int {
	total := 0
	for _, n := range counts {
		total += n
	}
	return total
}

var counts = map[string]int{"a": 1, "b": 2}
