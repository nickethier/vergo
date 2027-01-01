package core_test

import (
	"maps"
	"reflect"
	"slices"
	"testing"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/core/testdata/sharedreader"
)

func TestSharedReader(t *testing.T) {
	cases := map[string]any{
		"Message": sharedreader.Message,
		"Header":  sharedreader.Header,
		"Two":     sharedreader.Two,
		"Unread":  sharedreader.Unread,
		"Fill":    sharedreader.Fill,
		"Yes":     sharedreader.Yes,
		"No":      sharedreader.No,
		"Zero":    sharedreader.Zero,
	}
	names := slices.Sorted(maps.Keys(cases))
	for _, arch := range []string{"amd64", "386"} {
		t.Setenv("GOARCH", arch)
		roots, errs, err := core.LoadEach("./testdata/sharedreader", ".", names)
		if err != nil {
			t.Fatal(err)
		}
		for i, name := range names {
			fn := cases[name]
			t.Run(arch+"/"+name, func(t *testing.T) {
				if errs[i] != nil {
					t.Fatal(errs[i])
				}
				p := roots[i]
				q, _ := replayModel(t, p)
				for _, data := range [][]byte{nil, {}, {0}, {1}, {2}, {3, 1}, {3, 1, 2}, {3, 1, 2, 3}, {0, 2, 3}, {1, 2, 3, 4}, {255, 0, 1}, {0xc2, 0xa2}, {0xc2, 0xa2, 0x11}} {
					want := reflect.ValueOf(fn).Call([]reflect.Value{reflect.ValueOf(data)})
					input := make([]uint64, len(data))
					for i, v := range data {
						input[i] = uint64(v)
					}
					for _, model := range []*core.Program{p, q} {
						got, err := core.Eval(model, []core.Value{{Slice: input}})
						if err != nil || len(got) != len(want) {
							t.Fatalf("%x: %v, %v", data, got, err)
						}
						for i, v := range want {
							var word uint64
							switch v.Kind() {
							case reflect.Bool:
								if v.Bool() {
									word = 1
								}
							case reflect.Int:
								word = uint64(v.Int())
							default:
								word = v.Uint()
							}
							if got[i].Word != word {
								t.Fatalf("%x result %d = %d, want %d", data, i, got[i].Word, word)
							}
						}
					}
				}
			})
		}
	}
}
