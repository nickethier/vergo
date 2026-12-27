package payment

import (
	"bufio"
	"bytes"
	"context"
	"errors"
	"io"
	"net/http"
	"strconv"
	"testing"
	"time"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simnet"
)

// paymentState is what the model and your code must agree on after every step.
// Only the model has order, waiting. Observe below lists the variables to compare.
type paymentState struct {
	Confirmed int
	Paid      itf.Set // Set[int]
	Charges   int
	Conns     map[int]conn // int -> { open: bool, toServer: List[int], toClient: List[int] }
}

type conn struct {
	Open     bool
	ToServer []int
	ToClient []int
}

// paymentDriver runs the steps that the model chooses against your code.
type paymentDriver struct {
	mbt.Dispatcher
	network   *simnet.Streams
	server    *Server
	http      *http.Server
	client    *Client
	confirmed int

	ctx  context.Context // ends when the client stops
	stop context.CancelFunc
}

// Reset starts a fresh service for each trace, in the state of the model's init.
func (d *paymentDriver) Reset(ctx context.Context) error {
	// The network holds what both sides write until the model delivers it.
	d.network = simnet.NewStreams()
	listener, err := d.network.Listen("shop")
	if err != nil {
		return err
	}
	d.server = &Server{}
	d.http = &http.Server{Handler: d.server}
	go d.http.Serve(listener)
	d.client = &Client{
		HTTP: &http.Client{
			Transport: &http.Transport{DialContext: d.network.Dialer("customer")},
			Timeout:   10 * time.Second,
		},
		URL: "http://shop", Pause: time.Second,
	}
	d.ctx, d.stop = context.WithCancel(ctx)
	d.Dispatcher = mbt.Actions(
		mbt.Bind("pay", func(ctx context.Context, _ struct{}) error {
			order := d.confirmed + 1
			go func() {
				if d.client.Pay(d.ctx, order) == nil {
					d.confirmed++
				}
			}()
			return nil
		}),
		mbt.Bind("retry", func(ctx context.Context, _ struct{}) error {
			time.Sleep(d.client.Pause)
			return nil
		}),
		mbt.Bind("requestArrives", func(ctx context.Context, in struct {
			Conn int
		}) error {
			stream, err := d.network.Stream(in.Conn)
			if err != nil {
				return err
			}
			return stream.ToServer.Deliver()
		}),
		mbt.Bind("answerArrives", func(ctx context.Context, _ struct{}) error {
			return d.last().ToClient.Deliver()
		}),
		mbt.Bind("connectionBreaks", func(ctx context.Context, _ struct{}) error {
			d.last().Reset()
			return nil
		}),
		mbt.Bind("clientTimesOut", func(ctx context.Context, _ struct{}) error {
			time.Sleep(d.client.HTTP.Timeout)
			return nil
		}),
	)
	return nil
}

// Snapshot reads the state from your code. Do not compute it from the actions,
// because then the test would compare the model with itself.
func (d *paymentDriver) Snapshot(ctx context.Context) (paymentState, error) {
	s := paymentState{Confirmed: d.confirmed, Charges: d.server.charges, Conns: map[int]conn{}}
	for order := range d.server.paid {
		s.Paid.Elements = append(s.Paid.Elements, order)
	}
	for _, stream := range d.network.Streams() {
		c := conn{Open: stream.Open()}
		var err error
		if c.ToServer, err = requests(stream.ToServer.Pending()); err != nil {
			return s, err
		}
		// An answer means nothing once the client has closed the connection.
		if c.Open {
			if c.ToClient, err = answers(stream.ToClient.Pending()); err != nil {
				return s, err
			}
		}
		s.Conns[stream.ID] = c
	}
	return s, nil
}

// Close stops everything that Reset or an action started.
func (d *paymentDriver) Close() error {
	d.stop()
	d.client.HTTP.CloseIdleConnections()
	return errors.Join(d.http.Close(), d.network.Close())
}

func (d *paymentDriver) last() *simnet.Stream {
	streams := d.network.Streams()
	return streams[len(streams)-1]
}

// requests reads the orders from the HTTP requests on their way.
func requests(data []byte) ([]int, error) {
	var orders []int
	for r := bufio.NewReader(bytes.NewReader(data)); ; {
		if _, err := r.Peek(1); err == io.EOF {
			return orders, nil
		}
		req, err := http.ReadRequest(r)
		if err != nil {
			return nil, err
		}
		order, err := strconv.Atoi(req.URL.Path[1:])
		if err != nil {
			return nil, err
		}
		orders = append(orders, order)
	}
}

// answers reads the orders from the HTTP answers on their way.
func answers(data []byte) ([]int, error) {
	var orders []int
	for r := bufio.NewReader(bytes.NewReader(data)); ; {
		if _, err := r.Peek(1); err == io.EOF {
			return orders, nil
		}
		resp, err := http.ReadResponse(r, nil)
		if err != nil {
			return nil, err
		}
		body, err := io.ReadAll(resp.Body)
		if err != nil {
			return nil, err
		}
		order, err := strconv.Atoi(string(body))
		if err != nil {
			return nil, err
		}
		orders = append(orders, order)
	}
}

func TestPaymentMBT(t *testing.T) {
	mbt.Run(t, mbt.Config[paymentState]{
		Spec: "payment.qnt", Module: "payment", Invariant: "chargesOnce",
		// vergo regress add keeps the steps that found a bug here.
		RegressionsDir: "testdata/payment",
		// The seed makes every run try the same steps. Remove it to try new ones
		// each time, in a nightly job for example.
		Traces: 50, MaxSteps: 20, Seed: "1",
		Observe:   []string{"confirmed", "paid", "charges", "conns"},
		NewDriver: func() mbt.Driver[paymentState] { return &paymentDriver{} },
		// The test fails if the model never takes one of these steps.
		Require: map[string]mbt.CoverageGate{
			"pay":              mbt.Action("pay").AtLeast(1),
			"retry":            mbt.Action("retry").AtLeast(1),
			"requestArrives":   mbt.Action("requestArrives").AtLeast(1),
			"answerArrives":    mbt.Action("answerArrives").AtLeast(1),
			"connectionBreaks": mbt.Action("connectionBreaks").AtLeast(1),
			"clientTimesOut":   mbt.Action("clientTimesOut").AtLeast(1),
		},
	})
}
