package pageoracle

import (
	"encoding/json"
	"fmt"
	"math/rand"
	"strconv"
	"testing"
)

func TestNativeMetadata(t *testing.T) {
	rng := rand.New(rand.NewSource(9))
	ids := []uint64{0, 1, 1 << 32, 1 << 63, ^uint64(0) - 1, ^uint64(0)}
	for range 26 {
		ids = append(ids, rng.Uint64())
	}
	for _, id := range ids {
		root := Bucket{Page: id, Sequence: rng.Uint64()}
		reserve := Bucket{Page: ^id, Sequence: rng.Uint64()}
		next := Bucket{Page: rng.Uint64(), Sequence: ^id}
		a := Metadata{Root: root, Reserve: reserve, ID: id}
		b := Reordered{Root: root, Reserve: reserve, ID: id}
		var states [3]Metadata
		capture := func(i int) {
			if a.Root != b.Root || a.ID != b.ID || a.Reserve != b.Reserve {
				t.Fatal("layouts disagree")
			}
			states[i] = a
		}
		capture(0)
		a.Advance()
		b.Advance()
		capture(1)
		a.Replace(next)
		b.Replace(next)
		capture(2)
		data, err := json.Marshal(struct {
			States [3]Metadata
			Input  Bucket
		}{states, next})
		if err != nil {
			t.Fatal(err)
		}
		fmt.Printf("nested/%d/ %s\n", strconv.IntSize, data)
	}
}
