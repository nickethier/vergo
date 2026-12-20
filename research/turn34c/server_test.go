package turnpilot

import (
	"errors"
	"fmt"
	"net"
	"sync/atomic"
	"testing/synctest"

	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
	"github.com/pion/turn/v4"
)

const serverPort = 3478

func udp(port int) *net.UDPAddr {
	return &net.UDPAddr{IP: net.IPv4(127, 0, 0, 1), Port: port}
}

// TURN encodes UDP addresses, while simnet routes by endpoint name.
// Track reads so quiescent snapshots can also check worker liveness.
type socket struct {
	net.PacketConn
	addr    *net.UDPAddr
	reading atomic.Bool
}

func (s *socket) LocalAddr() net.Addr { return s.addr }
func (s *socket) WriteTo(b []byte, a net.Addr) (int, error) {
	return s.PacketConn.WriteTo(b, simnet.Addr(a.String()))
}
func (s *socket) ReadFrom(b []byte) (int, net.Addr, error) {
	s.reading.Store(true)
	n, from, err := s.PacketConn.ReadFrom(b)
	s.reading.Store(false)
	if err != nil {
		return n, nil, err
	}
	addr, err := net.ResolveUDPAddr("udp4", from.String())
	return n, addr, err
}

type service struct {
	wire     *simnet.Network
	clock    *simclock.Clock
	server   *turn.Server
	listener *socket
	relays   []*socket
	// Pion invokes this callback in its single listener goroutine.
	// Read only after synctest.Wait.
	ports map[int]int
}

func (s *service) listen(port int) (*socket, error) {
	a := udp(port)
	c, err := s.wire.ListenPacket(a.String(), s.clock)
	if err != nil {
		return nil, err
	}
	return &socket{PacketConn: c, addr: a}, nil
}

func (s *service) open() error {
	var err error
	s.listener, err = s.listen(serverPort)
	if err != nil {
		return err
	}
	s.ports = make(map[int]int)
	s.server, err = turn.NewServer(turn.ServerConfig{
		Realm: realm,
		AuthHandler: func(u, r string, _ net.Addr) ([]byte, bool) {
			return turn.GenerateAuthKey(user, realm, password), u == user && r == realm
		},
		PacketConnConfigs: []turn.PacketConnConfig{{PacketConn: s.listener, RelayAddressGenerator: s}},
		EventHandler: turn.EventHandler{OnAllocationCreated: func(src, _ net.Addr, _, _, _ string, relay net.Addr, _ int) {
			s.ports[src.(*net.UDPAddr).Port-5000] = relay.(*net.UDPAddr).Port
		}},
	})
	return err
}

func (*service) Validate() error { return nil }
func (*service) AllocateConn(string, int) (net.Conn, net.Addr, error) {
	return nil, nil, errors.New("TCP outside pilot")
}
func (s *service) AllocatePacketConn(_ string, _ int) (net.PacketConn, net.Addr, error) {
	c, err := s.listen(6001 + len(s.relays))
	if err != nil {
		return nil, nil, err
	}
	s.relays = append(s.relays, c)
	return c, c.addr, nil
}

func (s *service) shutdown() error {
	if s.server == nil {
		return nil
	}
	err := s.server.Close()
	// Pion asynchronously closes the relay sockets and stops their native
	// lifetime timers when the listener returns.
	synctest.Wait()
	if s.server.AllocationCount() != 0 {
		err = errors.Join(err, errors.New("allocation survived shutdown"))
	}
	for _, c := range append(s.relays, s.listener) {
		if _, _, e := s.wire.Deadlines(c.addr.String()); !errors.Is(e, net.ErrClosed) || c.reading.Load() {
			err = errors.Join(err, fmt.Errorf("socket %v did not retire", c.addr))
		}
	}
	return err
}
