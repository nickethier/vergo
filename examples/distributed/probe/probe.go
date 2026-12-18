// Package probe exchanges sequenced heartbeats over a net.PacketConn.
// The service has no dependency on the simulator or the model.
package probe

import (
	"encoding/binary"
	"errors"
	"io"
	"math"
	"net"
	"os"
	"time"
)

// Each request carries a nonzero sequence number. A reply adds the server's
// wall-clock sample in Unix seconds. Only the client measures timeouts.
func send(c net.PacketConn, to net.Addr, seq uint32, stamp *int64) error {
	var packet [12]byte
	binary.BigEndian.PutUint32(packet[:4], seq)
	size := 4
	if stamp != nil {
		binary.BigEndian.PutUint64(packet[4:], uint64(*stamp))
		size = len(packet)
	}
	n, err := c.WriteTo(packet[:size], to)
	if err == nil && n != size {
		return io.ErrShortWrite
	}
	return err
}

// Serve echoes probes until the socket is closed. Malformed packets are
// discarded. The extra byte distinguishes an oversized datagram from a
// valid request after ReadFrom truncation.
func Serve(c net.PacketConn, now func() time.Time) error {
	var buf [5]byte
	for {
		n, from, err := c.ReadFrom(buf[:])
		if err != nil {
			return err
		}
		if n != 4 {
			continue
		}
		seq := binary.BigEndian.Uint32(buf[:4])
		if seq == 0 {
			continue
		}
		stamp := now().Unix()
		if err := send(c, from, seq, &stamp); err != nil {
			return err
		}
	}
}

// Client is owned by Run. Inspect only when quiescent or after Run returns.
type Client struct {
	Sequence                   uint32
	Replies, Timeouts, Ignored int
	LastStamp                  int64
}

// Run sends a new probe on each timeout or matching response. Late and
// malformed replies cannot extend the deadline or complete the next probe.
// Closing c terminates Run with a network error.
func (p *Client) Run(c net.PacketConn, peer net.Addr, now func() time.Time, interval time.Duration) error {
	if interval <= 0 {
		return errors.New("probe interval must be positive")
	}
	var buf [13]byte
	for {
		if p.Sequence == math.MaxUint32 {
			return errors.New("probe sequence exhausted")
		}
		p.Sequence++
		if err := send(c, peer, p.Sequence, nil); err != nil {
			return err
		}
		if err := c.SetReadDeadline(now().Add(interval)); err != nil {
			return err
		}
		for {
			n, from, err := c.ReadFrom(buf[:])
			if errors.Is(err, os.ErrDeadlineExceeded) {
				p.Timeouts++
				break
			}
			if err != nil {
				return err
			}
			if n != 12 || from.Network() != peer.Network() || from.String() != peer.String() || binary.BigEndian.Uint32(buf[:4]) != p.Sequence {
				p.Ignored++
				continue
			}
			p.LastStamp = int64(binary.BigEndian.Uint64(buf[4:12]))
			p.Replies++
			break
		}
	}
}
