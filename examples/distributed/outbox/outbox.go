// Package outbox coordinates one transfer over an unreliable network. A single
// outbox slot identifies the logical transfer. Retries and duplicate packets
// have different transmission IDs but all refer to the same slot.
package outbox

import "github.com/nickethier/vergo/examples/distributed/concurrent/transfer"

// Store replaces one whole record atomically. A successful Sync makes it
// durable. The example assumes writes and syncs cannot fail and a crash may
// interrupt the service only between input events.
type Store[T any] interface {
	Read() T
	Write(T)
	Sync()
}

// Ledger co-locates the deduplication marker with the balances it protects.
type Ledger struct {
	Pool    transfer.Pool
	Applied bool
}

// Input is a local command, retry tick, or incoming packet.
type Input int

const (
	Submit Input = iota
	Retry
	Request
	Ack
)

// Defect selects a seeded negative control. Use Clean for the real protocol.
type Defect int

const (
	Clean Defect = iota
	LostRetry
	PrematureCompletion
	MissingSync
	DoubleApply
	OverflowKernel
)

// Coordinate runs until the inbox is closed. The initial durable phase is
// "new". The scheduler injects Retry ticks, including after a restart.
func Coordinate(inbox <-chan Input, phase Store[string], send func(Input), defect Defect) {
	for in := range inbox {
		switch in {
		case Submit:
			if phase.Read() == "new" {
				phase.Write("pending")
				phase.Sync()
				send(Request)
				if defect == PrematureCompletion {
					phase.Write("done")
					phase.Sync()
				}
			}
		case Retry:
			if phase.Read() == "pending" && defect != LostRetry {
				send(Request)
			}
		case Ack:
			if phase.Read() == "pending" {
				phase.Write("done")
				phase.Sync()
			}
		}
	}
}

// Work applies the transfer once. A lost acknowledgment can always be
// regenerated from durable state without calling Move again.
func Work(inbox <-chan Input, ledger Store[Ledger], send func(Input), defect Defect) {
	for in := range inbox {
		if in != Request {
			continue
		}
		l := ledger.Read()
		if !l.Applied || defect == DoubleApply {
			move := transfer.Move
			if defect == OverflowKernel {
				move = transfer.MoveWrap
			}
			pool, ok := move(l.Pool, 1)
			if !ok {
				continue
			}
			ledger.Write(Ledger{Pool: pool, Applied: true})
			if defect != MissingSync {
				ledger.Sync()
			}
		}
		send(Ack)
	}
}
