package dispatch

import (
	"encoding/json"
	"fmt"
	"testing"
)

func TestNativeDispatch(t *testing.T) {
	observe := func(name string, x []byte, b bool, call func() int) {
		result := -1
		defer func() {
			panicked := recover() != nil
			data, err := json.Marshal(struct {
				Name   string
				X      []byte
				B      bool
				Result int
				Panic  bool
			}{name, x, b, result, panicked})
			if err != nil {
				t.Fatal(err)
			}
			fmt.Println("dispatch", string(data))
		}()
		result = call()
	}
	for _, b := range []bool{false, true} {
		observe("Size", nil, b, func() int { return Size(b) })
		observe("Invoke", nil, b, func() int { return Invoke(b) })
		for _, x := range [][]byte{nil, {1}, {0, 255}, {255, 0}, {9, 9, 1}} {
			observe("First", x, b, func() int {
				if First(x, b) {
					return 1
				}
				return 0
			})
		}
	}
}
