package probe

import (
	"context"
	"encoding/binary"
	"net"
	"reflect"
	"testing"
	"testing/synctest"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simnet"
)

func TestMalformedPackets(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		var d driver
		defer func() {
			if err := d.Close(); err != nil {
				t.Error(err)
			}
		}()
		if err := d.Reset(t.Context()); err != nil {
			t.Fatal(err)
		}
		synctest.Wait()
		inject := func(c net.PacketConn, dest string, data []byte) {
			t.Helper()
			id := d.net.NextID()
			if _, err := c.WriteTo(data, simnet.Addr(dest)); err != nil {
				t.Fatal(err)
			}
			if err := d.net.Deliver(id); err != nil {
				t.Fatal(err)
			}
			synctest.Wait()
		}
		for _, packet := range [][]byte{nil, {1, 2, 3}, {0, 0, 0, 0}, {0, 0, 0, 1, 2}} {
			inject(d.sender.socket, "server", packet)
		}
		// An oversized reply starts with a valid sequence number. Reject
		// it even when the destination buffer cannot hold the full datagram.
		oversized := make([]byte, 40)
		binary.BigEndian.PutUint32(oversized, 1)
		inject(d.server.socket, "client", oversized)
		inject(d.server.socket, "client", oversized[:11])
		inject(d.sender.socket, "client", oversized[:12]) // wrong peer
		if d.client.Ignored != 3 || d.client.Replies != 0 || len(d.net.Pending()) != 1 {
			t.Fatal(d.client, d.net.Pending())
		}
		// The malformed frames must leave both workers able to handle valid data.
		for range 2 {
			if err := d.net.Deliver(d.net.Pending()[0].ID); err != nil {
				t.Fatal(err)
			}
			synctest.Wait()
		}
		if d.client.Replies != 1 {
			t.Fatal(d.client)
		}
	})
}

type sample struct {
	Action, Picks string
	Pending       []simnet.Envelope[[]byte]
	State         state
}
type recording struct {
	driver
	log           *[]sample
	action, picks string
}

func (d *recording) Step(ctx context.Context, action string, picks itf.Picks) error {
	d.action, d.picks = action, picks.String()
	return d.driver.Step(ctx, action, picks)
}
func (d *recording) Snapshot(ctx context.Context) (state, error) {
	s, err := d.driver.Snapshot(ctx)
	if err == nil {
		*d.log = append(*d.log, sample{d.action, d.picks, d.net.Pending(), s})
	}
	return s, err
}

// Re-generate the same seed in independent invocations and compare the
// actions, choices, raw packet histories and clock observations at each cut.
func TestRepeatSeed(t *testing.T) {
	run := func() []sample {
		var log []sample
		cfg := campaign()
		cfg.Traces = 8
		cfg.RegressionsDir = ""
		cfg.Require = nil
		cfg.NewDriver = func() mbt.Driver[state] { return &recording{log: &log} }
		mbt.Run(t, cfg)
		return log
	}
	a, b := run(), run()
	if len(a) == 0 || len(a) != len(b) {
		t.Fatalf("sample counts %d and %d", len(a), len(b))
	}
	for i := range a {
		if !reflect.DeepEqual(a[i], b[i]) {
			t.Fatalf("sample %d diverged: %+v vs %+v", i, a[i], b[i])
		}
	}
}
