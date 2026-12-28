package found

// Reads of an element of a package slice that has none. The model had no bounds
// check for them, so it gave the zero value where Go panics.
type group struct {
	Xs []int
	N  int
}

var (
	noNumbers  = map[int][]int{1: {5}, 2: {6, 7}}
	noWords    = map[string][]string{"a": {"p", "q"}, "b": {}}
	noRows     = [][]int{{1}, {}, {2, 3}}
	noTexts    = []string{}
	noElements []int
	noGroups   = map[string]group{"a": {[]int{1}, 2}}
)

func EmptyMissing(x int) int  { return noNumbers[9][0] }
func EmptyFound(x int) string { return noWords["b"][0] }
func EmptyRow(x int) int      { return noRows[1][x] }
func EmptyText(x int) string  { return noTexts[x] + "a" }
func EmptyNil(x int) int      { return noElements[x] }
func EmptyField(x int) int    { return noGroups["z"].Xs[0] }
func EmptyLength(x int) int   { return len(noNumbers[9]) + len(noTexts) }
func EmptyGuarded(x int) bool { return len(noElements) == 0 || noElements[0] == x }
func EmptyRange(x int) (n int) {
	for _, w := range noWords["b"] {
		n += len(w)
	}
	return n + x
}
func EmptySometimes(x int) int {
	if x > 5 {
		return noNumbers[8][0]
	}
	return x
}
func EmptyInLoop(x int) int {
	for i := range 2 {
		if noNumbers[8][i] == x {
			return 1
		}
	}
	return 0
}
