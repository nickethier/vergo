// Package handshakes reads and writes the first message of a connection.
package handshakes

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
)

const (
	protocol  = "tunnel/1"
	maxOption = 16
)

var (
	ErrProtocol = errors.New("handshake: other protocol")
	ErrOptions  = errors.New("handshake: too many options")
)

type fixed struct {
	Major, Minor uint8
	Flags        uint16
	Session      uint64
	Options      uint8
}

type Hello struct {
	Major, Minor uint8
	Flags        uint16
	Session      uint64
	Options      []Option
	Token        [16]byte
}

type Option struct {
	Code  uint8
	Value uint16
}

func readOption(r *bytes.Reader) (Option, error) {
	code, err := r.ReadByte()
	if err != nil {
		return Option{}, err
	}
	var value [2]byte
	if _, err := io.ReadFull(r, value[:]); err != nil {
		return Option{}, fmt.Errorf("option %d: %w", code, err)
	}
	return Option{Code: code, Value: binary.LittleEndian.Uint16(value[:])}, nil
}

func Parse(data []byte) (*Hello, error) {
	r := bytes.NewReader(data)
	name := make([]byte, len(protocol))
	if _, err := io.ReadFull(r, name); err != nil {
		return nil, err
	}
	if string(name) != protocol {
		return nil, ErrProtocol
	}
	var f fixed
	if err := binary.Read(r, binary.LittleEndian, &f); err != nil {
		return nil, fmt.Errorf("handshake: %w", err)
	}
	if f.Options > maxOption {
		return nil, ErrOptions
	}
	h := &Hello{Major: f.Major, Minor: f.Minor, Flags: f.Flags, Session: f.Session}
	for i := 0; i < int(f.Options); i++ {
		o, err := readOption(r)
		if err != nil {
			return nil, err
		}
		h.Options = append(h.Options, o)
	}
	if _, err := io.ReadFull(r, h.Token[:]); err != nil {
		return nil, err
	}
	return h, nil
}

// Marshal writes the message.
func (h *Hello) Marshal() []byte {
	out := make([]byte, len(protocol)+13)
	n := copy(out, protocol)
	out[n], out[n+1] = h.Major, h.Minor
	binary.LittleEndian.PutUint16(out[n+2:], h.Flags)
	binary.LittleEndian.PutUint64(out[n+4:], h.Session)
	out[n+12] = uint8(len(h.Options))
	for _, o := range h.Options {
		out = append(out, o.Code)
		out = binary.LittleEndian.AppendUint16(out, o.Value)
	}
	return append(out, h.Token[:]...)
}

func RuleOptionCount(data []byte) bool {
	h, err := Parse(data)
	return err != nil || len(h.Options) <= maxOption
}

func RuleShortHello(data []byte) bool {
	_, err := Parse(data)
	return len(data) >= 37 || err != nil
}
