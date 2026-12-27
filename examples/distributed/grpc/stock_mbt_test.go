package stock

import (
	"context"
	"errors"
	"net"
	"testing"
	"testing/synctest"

	"github.com/nickethier/vergo/pkg/itf"
	"github.com/nickethier/vergo/pkg/mbt"
	"github.com/nickethier/vergo/pkg/simnet"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
)

// stockState is what the model and your code must agree on after every step.
// Only the model has conn. Observe below lists the variables to compare.
type stockState struct {
	Reserved  itf.Set // Set[int]
	Left      int
	Confirmed int
}

// stockDriver runs the steps that the model chooses against your code.
type stockDriver struct {
	mbt.Dispatcher
	network   *simnet.Streams
	server    *Server
	grpc      *grpc.Server
	client    *grpc.ClientConn
	confirmed int

	ctx  context.Context // ends when the client stops
	stop context.CancelFunc
}

// Reset starts a fresh service for each trace, in the state of the model's init.
func (d *stockDriver) Reset(ctx context.Context) error {
	// The network holds what both sides write until the model delivers it.
	d.network = simnet.NewStreams()
	listener, err := d.network.Listen("shop")
	if err != nil {
		return err
	}
	d.server, d.grpc = NewServer(10), grpc.NewServer()
	Register(d.grpc, d.server)
	go d.grpc.Serve(listener)
	d.client, err = grpc.NewClient("passthrough:///shop",
		grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithContextDialer(func(ctx context.Context, address string) (net.Conn, error) {
			return d.network.Dial(ctx, "customer", address)
		}))
	if err != nil {
		return err
	}
	d.ctx, d.stop = context.WithCancel(ctx)
	d.Dispatcher = mbt.Actions(
		mbt.Bind("reserve", func(ctx context.Context, _ struct{}) error {
			return d.reserve()
		}),
		mbt.Bind("requestArrives", func(ctx context.Context, _ struct{}) error {
			return d.last().ToServer.Deliver()
		}),
		mbt.Bind("answerArrives", func(ctx context.Context, _ struct{}) error {
			return d.last().ToClient.Deliver()
		}),
		mbt.Bind("connectionBreaks", func(ctx context.Context, _ struct{}) error {
			d.last().Reset()
			return nil
		}),
	)
	return nil
}

// Snapshot reads the state from your code. Do not compute it from the actions,
// because then the test would compare the model with itself.
func (d *stockDriver) Snapshot(ctx context.Context) (stockState, error) {
	s := stockState{Confirmed: d.confirmed, Left: d.server.left}
	for order := range d.server.reserved {
		s.Reserved.Elements = append(s.Reserved.Elements, order)
	}
	return s, nil
}

// Close stops everything that Reset or an action started.
func (d *stockDriver) Close() error {
	d.stop()
	err := d.client.Close()
	d.network.Close()
	d.grpc.Stop()
	return err
}

func (d *stockDriver) last() *simnet.Stream {
	streams := d.network.Streams()
	return streams[len(streams)-1]
}

// reserve starts a call. On a new connection, HTTP/2 first exchanges settings.
// The model has no step for that, so it happens here. The request itself is
// written afterwards and stays on its way.
func (d *stockDriver) reserve() error {
	before := len(d.network.Streams())
	order := int32(d.confirmed + 1)
	go func() {
		if Reserve(d.ctx, d.client, order) == nil {
			d.confirmed++
		}
	}()
	synctest.Wait()
	if len(d.network.Streams()) > before {
		d.network.DeliverAll()
		synctest.Wait()
	}
	if len(d.last().ToServer.Pending()) == 0 {
		return errors.New("the client sent no request")
	}
	return nil
}

func TestStockMBT(t *testing.T) {
	mbt.Run(t, mbt.Config[stockState]{
		Spec: "stock.qnt", Module: "stock", Invariant: "takesOnce",
		// vergo regress add keeps the steps that found a bug here.
		RegressionsDir: "testdata/stock",
		// The seed makes every run try the same steps. Remove it to try new ones
		// each time, in a nightly job for example.
		Traces: 50, MaxSteps: 25, Seed: "1",
		Observe:   []string{"reserved", "left", "confirmed"},
		NewDriver: func() mbt.Driver[stockState] { return &stockDriver{} },
		// The test fails if the model never takes one of these steps.
		Require: map[string]mbt.CoverageGate{
			"reserve":          mbt.Action("reserve").AtLeast(1),
			"requestArrives":   mbt.Action("requestArrives").AtLeast(1),
			"answerArrives":    mbt.Action("answerArrives").AtLeast(1),
			"connectionBreaks": mbt.Action("connectionBreaks").AtLeast(1),
		},
	})
}
