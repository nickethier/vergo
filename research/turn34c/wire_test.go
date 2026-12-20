package turnpilot

import (
	"bytes"
	"encoding/binary"
	"errors"
	"fmt"
	"net"
	"testing"

	"github.com/pion/stun/v3"
)

// Test-only credentials and deterministic transaction IDs for the closed network.
// Each client starts one allocation. A timeout retransmits its original request.
const (
	user     = "pilot"
	realm    = "sim.test"
	password = "dummy"
)

func txID(client int, phase byte) [stun.TransactionIDSize]byte {
	return [stun.TransactionIDSize]byte{byte(client), phase}
}

func challenge(client int) ([]byte, error) {
	return allocate(client, "")
}

func allocate(client int, nonce string) ([]byte, error) {
	phase := byte(1)
	if nonce != "" {
		phase = 2
	}
	setters := []stun.Setter{
		stun.NewTransactionIDSetter(txID(client, phase)),
		stun.NewType(stun.MethodAllocate, stun.ClassRequest),
		stun.RawAttribute{Type: stun.AttrRequestedTransport, Value: []byte{17, 0, 0, 0}},
	}
	if nonce != "" {
		setters = append(setters, stun.NewUsername(user), stun.NewRealm(realm), stun.NewNonce(nonce), stun.NewLongTermIntegrity(user, realm, password))
	}
	m, err := stun.Build(setters...)
	if err != nil {
		return nil, err
	}
	return m.Raw, nil
}

func decodeAllocate(raw []byte) (*stun.Message, error) {
	m := stun.New()
	if err := stun.Decode(raw, m); err != nil {
		return nil, err
	}
	if m.Type.Method != stun.MethodAllocate || len(raw) != 20+int(m.Length) {
		return nil, errors.New("unexpected TURN method or datagram length")
	}
	return m, nil
}

func nonceFrom(raw []byte, client int) (string, error) {
	m, err := decodeAllocate(raw)
	if err != nil {
		return "", err
	}
	var code stun.ErrorCodeAttribute
	var r stun.Realm
	var nonce stun.Nonce
	if len(m.Attributes) != 3 || m.TransactionID != txID(client, 1) || m.Type.Class != stun.ClassErrorResponse ||
		code.GetFrom(m) != nil || code.Code != stun.CodeUnauthorized ||
		r.GetFrom(m) != nil || string(r) != realm || nonce.GetFrom(m) != nil || len(nonce) == 0 {
		return "", errors.New("expected TURN 401 challenge with realm and nonce")
	}
	return string(nonce), nil
}

func address(m *stun.Message, attr stun.AttrType) (int, error) {
	raw, err := m.Get(attr)
	var a stun.XORMappedAddress
	if err != nil || len(raw) != 8 || a.GetFromAs(m, attr) != nil || !a.IP.Equal(net.IPv4(127, 0, 0, 1)) {
		return 0, fmt.Errorf("invalid %v", attr)
	}
	return a.Port, nil
}

func relayPort(raw []byte) (int, error) {
	m, err := decodeAllocate(raw)
	if err != nil {
		return 0, err
	}
	return address(m, stun.AttrXORRelayedAddress)
}

func inspectPacket(raw []byte, client int) (bool, error) {
	m, err := decodeAllocate(raw)
	if err != nil {
		return false, err
	}
	if m.TransactionID != txID(client, 2) {
		return false, errors.New("wrong Allocate transaction")
	}
	// The pilot expects an authenticated packet with no trailing attributes.
	integrity, err := m.Get(stun.AttrMessageIntegrity)
	if err != nil || len(integrity) != 20 || m.Attributes[len(m.Attributes)-1].Type != stun.AttrMessageIntegrity {
		return false, errors.New("expected final MESSAGE-INTEGRITY")
	}
	if err := stun.NewLongTermIntegrity(user, realm, password).Check(m); err != nil {
		return false, err
	}
	switch m.Type.Class {
	case stun.ClassRequest:
		var nonce stun.Nonce
		if nonce.GetFrom(m) != nil || len(nonce) == 0 {
			return false, errors.New("missing Allocate nonce")
		}
		want, err := allocate(client, string(nonce))
		if err != nil || !bytes.Equal(raw, want) {
			return false, errors.New("unexpected UDP Allocate request")
		}
		return false, nil
	case stun.ClassSuccessResponse:
		mapped, err := address(m, stun.AttrXORMappedAddress)
		if len(m.Attributes) != 4 || err != nil || mapped != 5000+client {
			return false, errors.New("wrong mapped address")
		}
		relay, err := address(m, stun.AttrXORRelayedAddress)
		if err != nil || (relay != 6001 && relay != 6002) {
			return false, errors.New("wrong relayed address")
		}
		lifetime, err := m.Get(stun.AttrLifetime)
		if err != nil || len(lifetime) != 4 || binary.BigEndian.Uint32(lifetime) != 600 {
			return false, errors.New("unexpected allocation lifetime")
		}
		return true, nil
	default:
		return false, fmt.Errorf("unexpected Allocate class %v", m.Type.Class)
	}
}

func TestTURNWire(t *testing.T) {
	invite := stun.MustBuild(stun.NewTransactionIDSetter(txID(1, 1)), stun.NewType(stun.MethodAllocate, stun.ClassErrorResponse),
		&stun.ErrorCodeAttribute{Code: stun.CodeUnauthorized}, stun.NewNonce("nonce"), stun.NewRealm(realm))
	nonce, err := nonceFrom(invite.Raw, 1)
	if err != nil || nonce != "nonce" {
		t.Fatalf("challenge: %q %v", nonce, err)
	}
	if _, err := nonceFrom(invite.Raw, 2); err == nil {
		t.Fatal("accepted another client's challenge")
	}
	request, err := allocate(1, nonce)
	if err != nil {
		t.Fatal(err)
	}
	if reply, err := inspectPacket(request, 1); err != nil || reply {
		t.Fatalf("request: %v %v", reply, err)
	}
	response := func(mapped, relay int) []byte {
		ip := net.IPv4(127, 0, 0, 1)
		m := stun.MustBuild(stun.NewTransactionIDSetter(txID(1, 2)), stun.NewType(stun.MethodAllocate, stun.ClassSuccessResponse),
			&stun.XORMappedAddress{IP: ip, Port: mapped}, stun.RawAttribute{Type: stun.AttrLifetime, Value: []byte{0, 0, 2, 88}})
		if err := (stun.XORMappedAddress{IP: ip, Port: relay}).AddToAs(m, stun.AttrXORRelayedAddress); err != nil {
			t.Fatal(err)
		}
		if err := stun.NewLongTermIntegrity(user, realm, password).AddTo(m); err != nil {
			t.Fatal(err)
		}
		return m.Raw
	}
	good := response(5001, 6002)
	if reply, err := inspectPacket(good, 1); err != nil || !reply {
		t.Fatalf("reply: %v %v", reply, err)
	}
	if port, err := relayPort(good); err != nil || port != 6002 {
		t.Fatalf("relay port: %d %v", port, err)
	}
	if _, err := inspectPacket(good, 2); err == nil {
		t.Fatal("accepted another client's response")
	}
	damaged := bytes.Clone(good)
	damaged[len(damaged)-1] ^= 1
	for name, raw := range map[string][]byte{"clipped": good[:len(good)-1], "trailing": append(bytes.Clone(good), 0),
		"damaged": damaged, "mapped": response(5002, 6001), "relay": response(5001, 7000), "error": invite.Raw} {
		if _, err := inspectPacket(raw, 1); err == nil {
			t.Errorf("accepted %s response", name)
		}
	}
}
