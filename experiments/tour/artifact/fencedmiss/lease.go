// Package fenced demonstrates a single serialized lease issuer. Addresses
// identify trusted peers. The datagrams provide no authentication.
package fenced

import (
	"encoding/binary"
	"errors"
	"io"
	"math"
	"net"
	"sync/atomic"

	"github.com/nickethier/vergo/experiments/tour/artifact/fencedmiss/kernel"
)

// Store persists an entire record atomically. This example assumes successful
// writes and syncs. A crash before Sync rolls back to the previous record.
type Store[T any] interface {
	Read() T
	Write(T)
	Sync()
}

// Lease is the issuer record. Renewed is the last epoch extended.
type Lease struct {
	Owner                 string
	Epoch, Until, Renewed uint64
}

// Resource persists the highest accepted token and operation counters.
type Resource struct {
	High, Writes, Rejected uint64
}

type opcode byte

const (
	get opcode = iota + 1
	grant
	renew
	write
)

func decode(p []byte) (opcode, uint64, bool) {
	if len(p) != 9 {
		return 0, 0, false
	}
	op, token := opcode(p[0]), binary.BigEndian.Uint64(p[1:])
	return op, token, op >= get && op <= write && (op == get) == (token == 0)
}

func send(c net.PacketConn, to net.Addr, op opcode, token uint64) error {
	var p [9]byte
	p[0] = byte(op)
	binary.BigEndian.PutUint64(p[1:], token)
	n, err := c.WriteTo(p[:], to)
	if err == nil && n != len(p) {
		return io.ErrShortWrite
	}
	return err
}

func receive(c net.PacketConn, handle func(net.Addr, opcode, uint64) error) error {
	// Reserve an extra byte to detect truncated oversized datagrams.
	var buf [10]byte
	for {
		n, from, err := c.ReadFrom(buf[:])
		if err != nil {
			return err
		}
		op, token, ok := decode(buf[:n])
		if !ok {
			continue
		}
		if err := handle(from, op, token); err != nil {
			return err
		}
	}
}

// Issue consumes requests until the socket closes. ticks must be monotonic
// across issuer restarts. Each epoch can be extended once, by its owner.
// A repeated get after expiry is a new acquisition, even for the same client.
func Issue(c net.PacketConn, s Store[Lease], ticks func() uint64) error {
	const ttl = 2
	return receive(c, func(from net.Addr, op opcode, token uint64) error {
		l, now := s.Read(), ticks()
		switch op {
		case get:
			next := kernel.Next(l.Epoch)
			if now < l.Until || next == l.Epoch || now > math.MaxUint64-ttl {
				return nil
			}
			l = Lease{Owner: from.String(), Epoch: next, Until: now + ttl, Renewed: l.Renewed}
			s.Write(l)
			s.Sync()
			return send(c, from, grant, l.Epoch)
		case renew:
			if l.Owner == from.String() && l.Epoch == token && l.Renewed != token && now < l.Until && l.Until <= math.MaxUint64-ttl {
				l.Renewed = token
				l.Until += ttl
				s.Write(l)
				s.Sync()
			}
		}
		return nil
	})
}

// Protect serializes writes. The resource sees tokens, never issuer time.
// Repeated operations at the highest observed epoch are permitted.
func Protect(c net.PacketConn, s Store[Resource]) error {
	return receive(c, func(_ net.Addr, op opcode, token uint64) error {
		if op != write {
			return nil
		}
		r := s.Read()
		if kernel.Accept(token, r.High) {
			r.High = token
			r.Writes++
		} else {
			r.Rejected++
		}
		s.Write(r)
		s.Sync()
		return nil
	})
}

// Client retains the newest grant it has received. Only the issuer checks
// expiration. The client can send delayed or repeated writes.
type Client struct {
	Conn             net.PacketConn
	Issuer, Resource net.Addr
	token            atomic.Uint64
}

func (c *Client) Listen() error {
	return receive(c.Conn, func(from net.Addr, op opcode, token uint64) error {
		if op == grant && from.Network() == c.Issuer.Network() && from.String() == c.Issuer.String() {
			for old := c.token.Load(); token > old; old = c.token.Load() {
				if c.token.CompareAndSwap(old, token) {
					break
				}
			}
		}
		return nil
	})
}

func (c *Client) Acquire() error { return send(c.Conn, c.Issuer, get, 0) }

func (c *Client) Renew() error { return c.request(c.Issuer, renew) }

func (c *Client) Write() error { return c.request(c.Resource, write) }

func (c *Client) request(to net.Addr, op opcode) error {
	t := c.token.Load()
	if t == 0 {
		return errors.New("no grant received")
	}
	return send(c.Conn, to, op, t)
}
