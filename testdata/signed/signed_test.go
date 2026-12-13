package signed

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"strconv"
	"testing"
	"unicode/utf16"
	"unicode/utf8"
)

type observation struct {
	Function string
	Args     []int64
	Flag     uint64
	Want     []int64
}

func boolean(b bool) int64 {
	if b {
		return 1
	}
	return 0
}

func TestNativeOracle(t *testing.T) {
	var samples []observation
	matrix := func(required, completed, passed int, flag uint64) {
		args := []int64{int64(required), int64(completed), int64(passed)}
		c := Counts{required, completed, passed}
		samples = append(samples,
			observation{"matrixPassed", args, 0, []int64{boolean(matrixPassed(required, completed, passed))}},
			observation{"Counts.AllPassed", args, 0, []int64{boolean(c.AllPassed())}},
			observation{"MatrixViaHelper", args, 0, []int64{boolean(MatrixViaHelper(required, completed, passed))}},
		)
		a, b := MatrixTuple(required, completed, passed, flag)
		samples = append(samples, observation{"MatrixTuple", args, flag, []int64{boolean(a), boolean(b)}})
	}
	widen := func(r rune, i int, l int64) {
		a, b, c := Widen(r, i, l)
		samples = append(samples, observation{"Widen", []int64{int64(r), int64(i), l}, 0, []int64{boolean(a), boolean(b), boolean(c)}})
		x, y, z, w := WidenValues(r, i, r)
		samples = append(samples, observation{"WidenValues", []int64{int64(r), int64(i), int64(r)}, 0, []int64{x, int64(y), z, int64(w)}})
	}
	unicodeCase := func(r rune) {
		samples = append(samples,
			observation{"ValidRune", []int64{int64(r)}, 0, []int64{boolean(utf8.ValidRune(r))}},
			observation{"IsSurrogate", []int64{int64(r)}, 0, []int64{boolean(utf16.IsSurrogate(r))}},
		)
	}
	matrix(0, 0, 0, 0)
	matrix(-1, -1, -1, math.MaxUint64)
	matrix(1, 0, 1, 0)
	matrix(1, 1, 0, 1)
	matrix(1, 1, 1, math.MaxUint64)
	matrix(math.MinInt, math.MinInt, math.MinInt, 0)
	matrix(math.MaxInt, math.MaxInt, math.MaxInt, 1)
	widen(math.MinInt32, math.MinInt32, -2147483649)
	widen(-1, -1, 0)
	widen(0, math.MinInt, math.MinInt64)
	widen(math.MaxInt32, math.MaxInt, math.MaxInt64)
	widen(1, 1, 1)
	for _, r := range []rune{math.MinInt32, -1, 0, 'a', 0xd7ff, 0xd800, 0xdfff, 0xe000, 0x10ffff, 0x110000, math.MaxInt32} {
		unicodeCase(r)
	}
	random := rand.New(rand.NewSource(46))
	for range 12 {
		n, r, l := int(random.Uint64()), rune(random.Uint32()), int64(random.Uint64())
		matrix(n, n, n, random.Uint64())
		matrix(n, int(random.Uint64()), n, 0)
		widen(r, n, l)
		unicodeCase(r)
	}
	out, err := json.Marshal(samples)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("oracle/%d/: %s\n", strconv.IntSize, out)
}
