// These probes exercise net.Pipe inside a single synctest bubble.
package stream32c

import (
	"encoding/binary"
	"errors"
	"io"
	"net"
	"os"
	"testing"
	"testing/synctest"
	"time"
)

func frame(body string) []byte {
	wire := binary.BigEndian.AppendUint16(nil, uint16(len(body)))
	return append(wire, body...)
}

func TestSynchronousStep(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		a, b := net.Pipe()
		defer a.Close()
		defer b.Close()
		// A deadline lets the probe finish even though the driver cannot
		// schedule a read until its own write returns.
		start := time.Now()
		if err := a.SetWriteDeadline(start.Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		n, err := a.Write(frame("one"))
		if n != 0 || !errors.Is(err, os.ErrDeadlineExceeded) || time.Since(start) != time.Second {
			t.Fatalf("wrote %d bytes, err %v after %v", n, err, time.Since(start))
		}
	})
}

type result struct {
	n   int
	err error
}

// One frame may be in flight and one queued. Completion slots cover both.
func writer(conn net.Conn) (chan<- []byte, <-chan result) {
	queue := make(chan []byte, 1)
	done := make(chan result, 2)
	go func() {
		defer close(done)
		for wire := range queue {
			n, err := conn.Write(wire)
			done <- result{n, err}
			if err != nil {
				return
			}
		}
	}()
	return queue, done
}

func TestFramedDelivery(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		a, b := net.Pipe()
		defer a.Close()
		defer b.Close()
		start := time.Now()
		queue, done := writer(a)
		defer close(queue)
		queue <- frame("one")
		synctest.Wait()
		queue <- frame("two")
		select {
		case queue <- frame("three"):
			t.Fatal("backpressure missing")
		default:
		}
		// Split both length and payload. The receiver's read budget is
		// controlled by the driver, independent of goroutine scheduling.
		for i, want := range []string{"one", "two"} {
			var header [2]byte
			if _, err := io.ReadFull(b, header[:1]); err != nil {
				t.Fatal(err)
			}
			synctest.Wait()
			if len(done) != 0 || len(queue) != 1-i {
				t.Fatal("partial read advanced writer past frame boundary")
			}
			if _, err := io.ReadFull(b, header[1:]); err != nil {
				t.Fatal(err)
			}
			body := make([]byte, binary.BigEndian.Uint16(header[:]))
			for j := range body {
				if _, err := io.ReadFull(b, body[j:j+1]); err != nil {
					t.Fatal(err)
				}
			}
			got := <-done
			if string(body) != want || got.err != nil || got.n != len(want)+2 {
				t.Fatalf("received %q, wrote %d bytes, err %v", body, got.n, got.err)
			}
		}
		if !time.Now().Equal(start) {
			t.Fatal("delivery depended on bubble time")
		}
	})
}

func TestAbortDuringFrame(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		a, b := net.Pipe()
		defer a.Close()
		defer b.Close()
		queue, done := writer(a)
		defer close(queue)
		queue <- frame("one")
		var prefix [3]byte
		if _, err := io.ReadFull(b, prefix[:]); err != nil {
			t.Fatal(err)
		}
		queue <- frame("two")
		synctest.Wait()
		if err := b.Close(); err != nil {
			t.Fatal(err)
		}
		got := <-done
		if got.n != len(prefix) || !errors.Is(got.err, io.ErrClosedPipe) {
			t.Fatalf("wrote %d bytes, err %v", got.n, got.err)
		}
		if _, ok := <-done; ok {
			t.Fatal("attempted queued frame after peer close")
		}
	})
}
