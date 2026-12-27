package packets

import "testing"

// The results that a wrong model would miss.
func TestRejected(t *testing.T) {
	data := []byte{1, 2, 3}
	if b, n := Fill(data); b != 1 || n != 2 {
		t.Error("Fill reads something else")
	}
	if b, err := Exactly(data); string(b) != "\x01\x02" || err != nil {
		t.Error("Exactly reads something else")
	}
	if Shared(data) != 2 || Copied(data) != 2 || Kept(data) != 2 || Either(data, true) != 1 {
		t.Error("the decoders do not share a reader")
	}
	if Loud() != 2 || !Wrapped(ErrShort) || TypeName(3) != "int" {
		t.Error("wrong text")
	}
}

func TestProbes(t *testing.T) {
	if Restart([]byte{1, 2, 3}) != 6 {
		t.Error("an earlier decoder is still there")
	}
	if kind, body, err := Split([]byte{1, 2, 3}); kind != 1 || len(body) != 2 || err != nil {
		t.Error("wrong message")
	}
}
