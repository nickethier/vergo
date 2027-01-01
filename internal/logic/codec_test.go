package logic

import (
	"bytes"
	"encoding/binary"
	"encoding/hex"
	"errors"
	"testing"
)

// Hand-assembled from docs/design/logical-verification.md. Do not derive this from encode.
func overflowWire() []byte {
	wire, err := hex.DecodeString(
		"766572676f2e6f626c69676174696f6e00" + // vergo.obligation and NUL
			"000000010000000140" + // versions and width
			"000000020202" + // input sorts
			"00000004" + // node count
			"010200000000" + // arg(0)
			"010200000001" + // arg(1)
			"03020000000000000001" + // add(0,1)
			"06010000000000000002" + // le(0,2)
			"000000000000000300000000") // assumptions, conclusion, dependencies
	if err != nil {
		panic(err)
	}
	return wire
}

func TestRuleOverflowVector(t *testing.T) {
	wire := overflowWire()
	o, err := Decode(wire)
	if err != nil {
		t.Fatal(err)
	}
	clear(wire)
	clear(o.Bytes())
	if !bytes.Equal(o.Bytes(), overflowWire()) {
		t.Fatal("wire aliases obligation")
	}
	id := o.ID()
	if hex.EncodeToString(id[:]) != "8b77a30d70e0364f306fdfc521ed51b38938247fe6fae85b3abefa51adb9f913" {
		t.Fatalf("unexpected ID %x", id)
	}
}

func complexWire() []byte {
	return encode(Spec{Width: 32, Nodes: []Node{
		{Op: Const, Sort: Bool, Value: 1},
		{Op: Not, Sort: Bool, Args: []uint32{0}},
		{Op: Const, Sort: BV64, Value: 0xffeeddccbbaa9988},
		{Op: Const, Sort: BV64, Value: 1},
		{Op: Sub, Sort: BV64, Args: []uint32{2, 3}},
		{Op: Ite, Sort: BV64, Args: []uint32{1, 4, 2}},
		{Op: Lt, Sort: Bool, Args: []uint32{5, 3}},
		{Op: Const, Sort: BV8, Value: 255},
		{Op: Eq, Sort: Bool, Args: []uint32{7, 7}},
	}, Assumptions: []uint32{0, 6}, Conclusion: 8, Dependencies: []ID{{1}, {2}}})
}

func TestCodecLengths(t *testing.T) {
	for _, wire := range [][]byte{overflowWire(), complexWire()} {
		if _, err := Decode(wire); err != nil {
			t.Fatal(err)
		}
		for i := range wire {
			if _, err := Decode(wire[:i]); err == nil {
				t.Fatalf("accepted truncation at %d", i)
			}
		}
		if _, err := Decode(append(wire, 0)); err == nil {
			t.Fatal("accepted trailing data")
		}
	}
	for _, pos := range []int{26, 32, 68, 76} {
		wire := overflowWire()
		binary.BigEndian.PutUint32(wire[pos:], ^uint32(0))
		if _, err := Decode(wire); !errors.Is(err, ErrLimit) {
			t.Errorf("count at %d: %v", pos, err)
		}
	}
	if _, err := Decode(make([]byte, MaxBytes+1)); !errors.Is(err, ErrLimit) {
		t.Errorf("wire limit: %v", err)
	}
}

func TestDecodeRejectsMalformed(t *testing.T) {
	for _, pos := range []int{0, 20, 24, 25, 30, 36, 37, 41, 73} {
		wire := overflowWire()
		wire[pos] = 255
		if _, err := Decode(wire); err == nil {
			t.Errorf("accepted mutation at %d", pos)
		}
	}
	for name, s := range map[string]Spec{
		"unsorted IDs":    {Width: 64, Nodes: []Node{{Op: Const, Sort: Bool}}, Dependencies: []ID{{2}, {1}}},
		"duplicate IDs":   {Width: 64, Nodes: []Node{{Op: Const, Sort: Bool}}, Dependencies: []ID{{1}, {1}}},
		"dead code":       {Width: 64, Nodes: []Node{{Op: Const, Sort: Bool}, {Op: Const, Sort: BV8}}},
		"duplicate nodes": {Width: 64, Nodes: []Node{{Op: Const, Sort: Bool}, {Op: Const, Sort: Bool}}, Assumptions: []uint32{0}, Conclusion: 1},
		"invalid literal": {Width: 64, Nodes: []Node{{Op: Const, Sort: Bool, Value: 2}}},
	} {
		if _, err := Decode(encode(s)); err == nil {
			t.Errorf("accepted %s", name)
		}
	}
}

func FuzzDecode(f *testing.F) {
	f.Add(overflowWire())
	f.Add(complexWire())
	f.Add([]byte{})
	f.Fuzz(func(t *testing.T, wire []byte) {
		o, err := Decode(wire)
		if err != nil {
			return
		}
		rebuilt, err := New(o.Spec())
		if err != nil || !bytes.Equal(rebuilt.Bytes(), wire) {
			t.Fatalf("accepted noncanonical obligation: %v", err)
		}
	})
}
