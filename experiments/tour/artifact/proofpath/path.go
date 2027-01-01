// Package proofpath defines the bounded handoff for additional native
// calculi. A solver proposes bytes or a model, never a trusted verdict.
package proofpath

import (
	"context"
	"encoding/binary"
	"errors"

	"github.com/nickethier/vergo/experiments/tour/artifact/certificate/format"
	"github.com/nickethier/vergo/experiments/tour/artifact/logic"
)

const (
	Branch     uint32 = 3
	Bits       uint32 = 4
	MaxPayload        = format.MaxBytes - format.HeaderSize
)

var ErrInvalid = errors.New("invalid proof payload")
var ErrUnsupported = errors.New("unsupported proof path")

// Exactly one of Proof or Witness is non-nil for a successful search.
// An empty Result with nil error denotes unknown. Check validates the
// payload against the given goal, including all assumptions. Resource
// exhaustion returns logic.ErrLimit. Caller independently validates models.
type Result struct {
	Proof   []byte
	Witness []uint64
}

type Calculus interface {
	Search(context.Context, *logic.Obligation) (Result, error)
	Check(context.Context, *logic.Obligation, []byte) error
}

// Pack uses the existing domain, version and ID followed by payload length.
func Pack(version uint32, id logic.ID, payload []byte) ([]byte, error) {
	if version != Branch && version != Bits || len(payload) == 0 {
		return nil, ErrInvalid
	}
	if len(payload) > MaxPayload {
		return nil, logic.ErrLimit
	}
	b := make([]byte, 0, format.HeaderSize+len(payload))
	b = append(b, format.Domain...)
	b = binary.BigEndian.AppendUint32(b, version)
	b = append(b, id[:]...)
	b = binary.BigEndian.AppendUint32(b, uint32(len(payload)))
	return append(b, payload...), nil
}

// Unpack leaves other versions for the original canonical decoder.
func Unpack(id logic.ID, wire []byte) (uint32, []byte, error) {
	const i = len(format.Domain)
	if len(wire) < i+4 || string(wire[:i]) != format.Domain {
		return 0, nil, nil
	}
	v := binary.BigEndian.Uint32(wire[i:])
	if v != Branch && v != Bits {
		return 0, nil, nil
	}
	if len(wire) > format.MaxBytes {
		return v, nil, logic.ErrLimit
	}
	if len(wire) <= format.HeaderSize || logic.ID(wire[i+4:i+36]) != id || binary.BigEndian.Uint32(wire[i+36:]) != uint32(len(wire)-format.HeaderSize) {
		return v, nil, ErrInvalid
	}
	return v, wire[format.HeaderSize:], nil
}
