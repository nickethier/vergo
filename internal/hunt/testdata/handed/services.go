package handed

import (
	"context"
	"errors"
	"fmt"
)

type dLine struct{ Q, P int }
type dOrder struct {
	ID    string
	Total int
	Disc  int
	Lines []dLine
	Tags  []string
}
type dTx interface {
	Put(o dOrder) error
	Lines(id string, ls []dLine) (int, error)
}
type dDB interface {
	Tx(fn func(t dTx) error) error
	Each(fn func(o dOrder) bool) error
	Pub(b []byte) error
}
type dLog interface {
	Print(msg string, n int, ok bool)
}
type dCfg struct{ Max, Tries int }
type dSum struct {
	N, Open, Big int
	Last         string
	Cut          bool
	In           dCfg
}

func DSum(db dDB, cfg dCfg, log dLog, limit int) (dSum, error) {
	var sum dSum
	err := db.Each(func(o dOrder) bool {
		if sum.N >= limit {
			sum.Cut = true
			return false
		}
		sum.N++
		sum.In.Max += o.Total
		sum.Big = max(sum.Big, o.Total-o.Disc)
		sum.Last = o.ID
		return true
	})
	return sum, err
}

func DReset(db dDB, cfg dCfg, log dLog, limit int) (int, dSum) {
	sum := dSum{N: 2, Last: "x"}
	resets := 0
	_ = db.Each(func(o dOrder) bool {
		sum.N += o.Total
		if sum.N > limit {
			old := sum
			sum = dSum{Open: old.N, N: old.Open + 1}
			resets++
		}
		return true
	})
	return resets, sum
}

func DSwap(db dDB, cfg dCfg, log dLog, a, b int) dCfg {
	c := dCfg{a, b}
	_ = db.Each(func(o dOrder) bool {
		c = dCfg{Max: c.Tries, Tries: c.Max + o.Total}
		return o.Disc == 0
	})
	return c
}

func DStore(db dDB, cfg dCfg, log dLog, id string, ls []dLine, n int) (dOrder, error) {
	o := dOrder{ID: id, Lines: ls}
	if n > 5 {
		o.Disc = n
	}
	stored := 0
	err := db.Tx(func(t dTx) error {
		if t == nil {
			return errors.New("closed")
		}
		if err := t.Put(o); err != nil {
			return fmt.Errorf("put: %w", err)
		}
		k, err := t.Lines(o.ID, o.Lines)
		stored += k
		return err
	})
	if err != nil {
		log.Print("failed", n, err == nil)
		return dOrder{}, err
	}
	return dOrder{ID: o.ID, Total: stored, Disc: o.Disc}, nil
}

func DBatch(db dDB, cfg dCfg, log dLog, ids []string, size int) (sent, batches int, err error) {
	var body []byte
	pending := 0
	flush := func() error {
		if pending == 0 {
			return nil
		}
		if err := db.Pub(body); err != nil {
			return fmt.Errorf("batch %d: %w", batches, err)
		}
		sent += pending
		batches++
		body, pending = nil, 0
		return nil
	}
	for _, id := range ids {
		if id == "" {
			continue
		}
		body = append(append(body, id...), '\n')
		pending++
		if pending >= size {
			if err := flush(); err != nil {
				return sent, batches, err
			}
		}
	}
	if err := flush(); err != nil {
		return sent, batches, err
	}
	return sent, batches, nil
}

// DBatchBad goes on after a failed call, so it reads what it handed over.
func DBatchBad(db dDB, cfg dCfg, log dLog, ids []string, size int) (n int) {
	var body []byte
	for _, id := range ids {
		body = append(body, id...)
		if len(body) >= size {
			if db.Pub(body) != nil {
				n++
				continue
			}
			body = nil
		}
	}
	return n + int(body[0])
}

func DLater(d dDB, xs []int, k int) (out int) {
	add := func(x int) { out += x * k }
	for _, x := range xs {
		add(x)
		k++
	}
	add(1)
	return out
}

func DTwo(xs []int) (a, b int) {
	incA := func() int { a++; return a }
	incB := func(n int) { b += n * incA() }
	for _, x := range xs {
		if x > 0 {
			incB(x)
		} else {
			incA()
		}
	}
	return
}

func DCtx(ctx context.Context, d dDB, xs []string) (done int, err error) {
	stop := func(e error) { err = e }
	for _, x := range xs {
		if ctx.Err() != nil {
			stop(ctx.Err())
			return
		}
		if e := d.Pub([]byte(x)); e != nil {
			stop(e)
			return
		}
		done++
	}
	return
}

func DTries(db dDB, cfg dCfg, log dLog, o dOrder) (n int) {
	for n < cfg.Tries && n < 9 {
		n++
		if db.Tx(nil) == nil {
			return n
		}
	}
	return -n
}

func DTags(db dDB, cfg dCfg, log dLog, d dTx, o dOrder) int {
	_ = d.Put(o)
	log.Print("put", len(o.Tags), true)
	return cfg.Max + len(o.Lines)
}

// DAlias keeps the handed list in a struct and reads it there.
func DAlias(d dTx, ls []dLine) int {
	if len(ls) == 0 {
		return 0
	}
	_, _ = d.Lines("a", ls)
	o := dOrder{ID: "b", Lines: ls}
	return o.Lines[0].Q
}

func DE1(db dDB, cfg dCfg, log dLog, limit int) (dSum, bool) {
	x, err := DSum(db, cfg, log, limit)
	return x, err == nil
}
func DE2(db dDB, cfg dCfg, log dLog, id string, ls []dLine, n int) (string, int, int, bool) {
	o, err := DStore(db, cfg, log, id, ls, n)
	return o.ID, o.Total, o.Disc, err == nil
}
func DE3(db dDB, cfg dCfg, log dLog, ids []string, size int) (int, int, bool) {
	a, b, err := DBatch(db, cfg, log, ids, size)
	return a, b, err == nil
}
func DE4(ctx context.Context, d dDB, xs []string) (int, bool) {
	a, err := DCtx(ctx, d, xs)
	return a, err == nil
}
