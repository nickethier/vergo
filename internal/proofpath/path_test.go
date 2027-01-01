package proofpath

import (
	"bytes"
	"github.com/nickethier/vergo/internal/logic"
	"testing"
)

func TestFrame(t *testing.T) {
	id := logic.ID{1}
	for _, v := range []uint32{Branch, Bits} {
		b, e := Pack(v, id, []byte{1, 2})
		if e != nil {
			t.Fatal(e)
		}
		ver, p, e := Unpack(id, b)
		if ver != v || e != nil || !bytes.Equal(p, []byte{1, 2}) {
			t.Fatal(ver, p, e)
		}
		for _, bad := range [][]byte{b[:len(b)-1], append(b, 0)} {
			if _, _, e := Unpack(id, bad); e == nil {
				t.Fatal("bad length")
			}
		}
		if _, _, e := Unpack(logic.ID{}, b); e == nil {
			t.Fatal("wrong goal")
		}
	}
}
