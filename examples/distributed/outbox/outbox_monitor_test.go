package outbox

import (
	"os"
	"strconv"
	"testing"
	"testing/synctest"

	"github.com/nickethier/vergo/examples/distributed/concurrent/transfer"
	"github.com/nickethier/vergo/pkg/shared/quint"
	"github.com/nickethier/vergo/pkg/simnet"
	"github.com/nickethier/vergo/pkg/trace"
)

// Observe persistence at the storage boundary independently of the service.
type audited[T any] struct {
	simnet.Store[T]
	onSync func(T)
}

func (s *audited[T]) Sync() {
	s.Store.Sync()
	s.onSync(s.Durable())
}

// Each endpoint records local sequence numbers. The merged log deliberately
// puts the worker's first receive before the coordinator's first send.
func history(t *testing.T, defect Defect) []trace.CausalEvent {
	t.Helper()
	var coordinator, worker []trace.CausalEvent
	synctest.Test(t, func(t *testing.T) {
		var wire simnet.Router[Input]
		record := func(node, tag string, value any, send, receive string) {
			log := &coordinator
			if node == "w" {
				log = &worker
			}
			*log = append(*log, trace.CausalEvent{
				Node: node, Seq: len(*log) + 1, Send: send, Receive: receive,
				Event: trace.Event{Tag: tag, Value: value},
			})
		}
		phase := &audited[string]{onSync: func(v string) {
			if v == "done" {
				record("c", "Completed", nil, "", "")
			}
		}}
		ledger := &audited[Ledger]{onSync: func(l Ledger) {
			record("w", "Applied", l.Pool.B, "", "")
		}}
		phase.Write("new")
		phase.Store.Sync()
		ledger.Write(Ledger{Pool: transfer.Pool{A: 3}})
		ledger.Store.Sync()

		c, w := make(chan Input), make(chan Input)
		defer close(c)
		defer close(w)
		go Coordinate(c, phase, func(m Input) {
			id := wire.Send("c", "w", m)
			record("c", "RequestSent", nil, strconv.Itoa(id), "")
		}, defect)
		go Work(w, ledger, func(m Input) {
			id := wire.Send("w", "c", m)
			record("w", "AckSent", nil, strconv.Itoa(id), "")
		}, defect)

		deliver := func(id int) {
			t.Helper()
			e, err := wire.Deliver(id)
			if err != nil {
				t.Fatal(err)
			}
			switch e.Body {
			case Request:
				record("w", "RequestReceived", nil, "", strconv.Itoa(id))
				w <- Request
			case Ack:
				record("c", "AckReceived", nil, "", strconv.Itoa(id))
				c <- Ack
			default:
				t.Fatalf("unexpected packet %v", e)
			}
			synctest.Wait()
		}
		c <- Submit
		synctest.Wait()
		deliver(1)
		if err := wire.Drop(2); err != nil {
			t.Fatal(err)
		}
		c <- Retry
		synctest.Wait()
		deliver(3)
		deliver(4)
		if phase.Durable() != "done" {
			t.Fatal("transfer did not complete after retry")
		}
	})
	return append(worker, coordinator...)
}

var monitor = trace.MonitorConfig{Spec: "verify/monitor.qnt", Module: "monitor"}

func TestOutboxMonitor(t *testing.T) {
	cfg := monitor
	cfg.Exhaustive = true
	cfg.MaxOrders = 128
	cfg.FinalSeq = map[string]int{"c": 4, "w": 5}
	trace.Monitor(t, history(t, Clean), cfg)
}

func TestOutboxMonitorNegativeControls(t *testing.T) {
	if _, err := quint.Resolve(); err != nil {
		if os.Getenv("VERGO_REQUIRE_QUINT") == "1" {
			t.Fatal(err)
		}
		t.Skip(err)
	}
	for _, defect := range []Defect{DoubleApply, MissingSync} {
		report, err := trace.ExecuteMonitor(t, history(t, defect), monitor)
		if err != nil || report.Status != trace.StatusRefuted {
			t.Fatalf("defect %d: want protocol refutation, got %q, %v", defect, report.Status, err)
		}
	}
}
