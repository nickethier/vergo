package simnet_test

import (
	"context"
	"errors"
	"io"
	"net"
	"net/http"
	"os"
	"strings"
	"syscall"
	"testing"
	"testing/synctest"
	"time"

	"github.com/nickethier/vergo/pkg/simclock"
	"github.com/nickethier/vergo/pkg/simnet"
)

// connect returns both sides of a new connection from a to b.
func connect(t *testing.T, wire *simnet.Streams) (client, server net.Conn, st *simnet.Stream) {
	t.Helper()
	l, err := wire.Listen("b")
	if err != nil {
		t.Fatal(err)
	}
	defer l.Close()
	if client, err = wire.Dial(t.Context(), "a", "b"); err != nil {
		t.Fatal(err)
	}
	if server, err = l.Accept(); err != nil {
		t.Fatal(err)
	}
	all := wire.Streams()
	return client, server, all[len(all)-1]
}

func write(t *testing.T, c net.Conn, data string) {
	t.Helper()
	if n, err := io.WriteString(c, data); err != nil || n != len(data) {
		t.Fatalf("wrote %d, %v", n, err)
	}
}

func readString(c net.Conn) (string, error) {
	b := make([]byte, 100)
	n, err := c.Read(b)
	return string(b[:n]), err
}

func wantRead(t *testing.T, c net.Conn, want string, wantErr error) {
	t.Helper()
	if got, err := readString(c); got != want || !errors.Is(err, wantErr) {
		t.Fatalf("read %q, %v, want %q, %v", got, err, want, wantErr)
	}
}

func TestStreamDelivery(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewStreams()
		client, server, st := connect(t, wire)
		if st.ID != 1 || st.From != "a" || st.To != "b" || server.RemoteAddr().String() != "a" || client.RemoteAddr() != server.LocalAddr() {
			t.Fatalf("%+v", st)
		}
		if err := st.ToServer.Deliver(); err == nil || !strings.Contains(err.Error(), "nothing is on its way") {
			t.Fatal(err)
		}
		got := make(chan string, 1)
		go func() { s, _ := readString(server); got <- s }()
		write(t, client, "hel")
		write(t, client, "lo")
		synctest.Wait()
		if len(got) != 0 || string(st.ToServer.Pending()) != "hello" {
			t.Fatal("bytes arrived without a delivery")
		}
		if err := st.ToServer.DeliverBytes(1); err != nil {
			t.Fatal(err)
		}
		if s := <-got; s != "h" {
			t.Fatal(s)
		}
		if err := st.ToServer.DeliverBytes(5); err == nil {
			t.Fatal("delivered more than there is")
		}
		if err := st.ToServer.Deliver(); err != nil {
			t.Fatal(err)
		}
		wantRead(t, server, "ello", nil)

		// Half-close. The server can still answer.
		if err := client.(interface{ CloseWrite() error }).CloseWrite(); err != nil {
			t.Fatal(err)
		}
		if _, err := client.Write([]byte("x")); !errors.Is(err, syscall.EPIPE) {
			t.Fatal(err)
		}
		if !st.ToServer.Closing() || !wire.DeliverAll() || wire.DeliverAll() {
			t.Fatal("the end was not on its way once")
		}
		wantRead(t, server, "", io.EOF)
		write(t, server, "bye")
		if err := server.Close(); err != nil || st.Open() {
			t.Fatal(err)
		}
		if err := server.Close(); !errors.Is(err, net.ErrClosed) {
			t.Fatal(err)
		}
		wire.DeliverAll()
		wantRead(t, client, "bye", nil)
		wantRead(t, client, "", io.EOF)
	})
}

func TestStreamBreaks(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewStreams()
		client, server, st := connect(t, wire)
		write(t, client, "arrived")
		wire.DeliverAll()
		write(t, client, "lost")
		st.Reset()
		if err := st.ToServer.Deliver(); err == nil || len(st.ToServer.Pending()) != 0 || st.Open() {
			t.Fatal("a broken connection delivers")
		}
		wantRead(t, server, "arrived", nil)
		wantRead(t, server, "", syscall.ECONNRESET)
		wantRead(t, client, "", syscall.ECONNRESET)
		if _, err := client.Write([]byte("x")); !errors.Is(err, syscall.EPIPE) {
			t.Fatal(err)
		}

		// A request to a server that has closed breaks the connection.
		client, server, st = connect(t, wire)
		server.Close()
		write(t, client, "late")
		if err := st.ToServer.Deliver(); err != nil {
			t.Fatal(err)
		}
		wantRead(t, client, "", syscall.ECONNRESET)

		if _, err := wire.Dial(t.Context(), "a", "b"); !errors.Is(err, syscall.ECONNREFUSED) {
			t.Fatal(err)
		}
		l, err := wire.Listen("b")
		if err != nil {
			t.Fatal(err)
		}
		if _, err := wire.Listen("b"); !errors.Is(err, syscall.EADDRINUSE) {
			t.Fatal(err)
		}
		// Nobody accepted this one when the listener closed.
		client, err = wire.Dialer("a")(t.Context(), "tcp", "b:80")
		if err != nil {
			t.Fatal(err)
		}
		l.Close()
		wantRead(t, client, "", syscall.ECONNRESET)
		if _, err := l.Accept(); !errors.Is(err, net.ErrClosed) {
			t.Fatal(err)
		}
		wire.Close()
		if _, err := wire.Listen("b"); !errors.Is(err, net.ErrClosed) {
			t.Fatal(err)
		}
		if _, err := wire.Dial(t.Context(), "a", "b"); !errors.Is(err, net.ErrClosed) {
			t.Fatal(err)
		}
	})
}

func TestStreamPartition(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewStreams()
		client, server, st := connect(t, wire)
		if _, err := wire.Listen("b"); err != nil {
			t.Fatal(err)
		}
		write(t, client, "held")
		wire.Partition("b", "a")
		if err := st.ToServer.Deliver(); err == nil || !strings.Contains(err.Error(), "partition") || wire.DeliverAll() {
			t.Fatal(err)
		}
		ctx, cancel := context.WithTimeout(t.Context(), time.Second)
		defer cancel()
		if _, err := wire.Dial(ctx, "a", "b"); !errors.Is(err, context.DeadlineExceeded) {
			t.Fatal(err)
		}
		dialed := make(chan error, 1)
		go func() { _, err := wire.Dial(t.Context(), "a", "b"); dialed <- err }()
		synctest.Wait()
		if len(dialed) != 0 || !wire.Partitioned("a", "b") {
			t.Fatal("dialed across a partition")
		}
		wire.Heal("a", "b")
		if err := <-dialed; err != nil {
			t.Fatal(err)
		}
		wire.DeliverAll()
		wantRead(t, server, "held", nil)
		wire.Close()
	})
}

func TestStreamDeadlines(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewStreams()
		clock := simclock.New(time.Unix(100, 0))
		wire.UseClock("b", clock)
		client, server, _ := connect(t, wire)

		start := time.Now()
		if err := client.SetReadDeadline(start.Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		wantRead(t, client, "", os.ErrDeadlineExceeded)
		if time.Since(start) != time.Second {
			t.Fatal(time.Since(start))
		}
		write(t, client, "a deadline to read does not stop a write")
		if err := client.SetDeadline(start); err != nil {
			t.Fatal(err)
		}
		if _, err := client.Write([]byte("x")); !errors.Is(err, os.ErrDeadlineExceeded) {
			t.Fatal(err)
		}
		client.SetDeadline(time.Time{})
		write(t, client, "!")

		// The server's deadline waits for its own clock.
		if err := server.SetReadDeadline(clock.Now().Add(time.Second)); err != nil {
			t.Fatal(err)
		}
		got := make(chan error, 1)
		go func() { _, err := readString(server); got <- err }()
		time.Sleep(time.Hour)
		synctest.Wait()
		if len(got) != 0 {
			t.Fatal("the bubble's time ended a deadline of the clock")
		}
		if err := clock.Advance(time.Second); err != nil {
			t.Fatal(err)
		}
		if err := clock.Fire(clock.Waiting()[0].ID); err != nil {
			t.Fatal(err)
		}
		if err := <-got; !errors.Is(err, os.ErrDeadlineExceeded) {
			t.Fatal(err)
		}
		server.SetReadDeadline(clock.Now().Add(time.Second))
		server.Close()
		if len(clock.Waiting()) != 0 {
			t.Fatal("Close left a deadline")
		}
		if err := server.SetDeadline(time.Time{}); !errors.Is(err, net.ErrClosed) {
			t.Fatal(err)
		}
	})
}

// Go's own client and server run on Streams unchanged.
func TestStreamHTTP(t *testing.T) {
	synctest.Test(t, func(t *testing.T) {
		wire := simnet.NewStreams()
		defer wire.Close()
		l, err := wire.Listen("server")
		if err != nil {
			t.Fatal(err)
		}
		handled := 0
		server := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			handled++
			io.Copy(w, r.Body)
		})}
		go server.Serve(l)
		defer server.Close()
		transport := &http.Transport{DialContext: wire.Dialer("client")}
		defer transport.CloseIdleConnections()
		client := &http.Client{Transport: transport, Timeout: time.Minute}
		post := func() <-chan string {
			done := make(chan string, 1)
			go func() {
				resp, err := client.Post("http://server/", "text/plain", strings.NewReader("hi"))
				if err != nil {
					done <- err.Error()
					return
				}
				defer resp.Body.Close()
				body, err := io.ReadAll(resp.Body)
				if err != nil {
					body = []byte(err.Error())
				}
				done <- string(body)
			}()
			synctest.Wait()
			return done
		}
		step := func(f *simnet.Flow) {
			t.Helper()
			if err := f.Deliver(); err != nil {
				t.Fatal(err)
			}
			synctest.Wait()
		}

		done := post()
		st, err := wire.Stream(1)
		if err != nil {
			t.Fatal(err)
		}
		step(st.ToServer)
		if handled != 1 || len(done) != 0 {
			t.Fatalf("handled %d requests, %d answers", handled, len(done))
		}
		step(st.ToClient)
		if got := <-done; got != "hi" {
			t.Fatal(got)
		}

		// The client uses the connection again. It breaks after the work.
		done = post()
		step(st.ToServer)
		st.Reset()
		if got := <-done; handled != 2 || !strings.Contains(got, "connection reset") {
			t.Fatalf("handled %d requests, client got %q", handled, got)
		}

		wire.Partition("client", "server")
		if got := <-post(); !strings.Contains(got, "context deadline exceeded") || len(wire.Streams()) != 1 {
			t.Fatal(got)
		}
	})
}
