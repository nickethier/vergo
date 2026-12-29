package errortexts

import (
	"errors"
	"fmt"
	"io"
	"strconv"
)

var ErrFull = errors.New("the shelf is full")

var errWrapped = fmt.Errorf("closed: %w", ErrFull)

type codeError int

func (c codeError) Error() string { return "code " + strconv.Itoa(int(c)) }

type fieldError struct {
	Field string
	Cause error
}

func (e *fieldError) Error() string { return e.Field + " is wrong" }

func (e *fieldError) Unwrap() error { return e.Cause }

func put(n int, s string) error {
	switch {
	case n < 0:
		return ErrFull
	case n == 0:
		return nil
	case n == 1:
		return errors.New(s)
	case n == 2:
		return io.EOF
	case n == 3:
		return errors.New("")
	}
	return fmt.Errorf("put %d of %s", n, s)
}

func Message(s string) string { return errors.New(s).Error() }

func Built(s string, n int) string { return errors.New(s + ": " + strconv.Itoa(n)).Error() }

func Put(n int, s string) string {
	err := put(n, s)
	if err == nil {
		return "none"
	}
	return err.Error()
}

func NilPanics(n int, s string) string { return put(n, s).Error() }

func Wrap(n int, s string) string {
	return fmt.Errorf("shelf %s: %w", s, put(n, s)).Error()
}

func Verbs(n int, s string) string {
	err := put(n, s)
	return fmt.Sprintf("%v|%s", err, err) + fmt.Errorf("%v %s %w%%", err, err, err).Error()
}

func Twice(n int, s string) (string, bool) {
	err := put(n, s)
	if err != nil {
		err = fmt.Errorf("again: %w", err)
	}
	if err != nil {
		err = fmt.Errorf("and: %w", err)
	}
	if err == nil {
		return "", false
	}
	return err.Error(), errors.Is(err, ErrFull)
}

func Code(n int) string {
	var err error = codeError(n)
	if n > 3 {
		err = errors.New("large")
	}
	return err.Error()
}

func Field(n int, s string) (string, bool) {
	var err error = &fieldError{Field: s, Cause: ErrFull}
	if n > 2 {
		err = errors.New(s)
	}
	return err.Error(), errors.Is(err, ErrFull)
}

func WrapCode(n int) string { return fmt.Errorf("x: %w", codeError(n)).Error() }

func Declared(n int) string {
	if n > 0 {
		return errWrapped.Error()
	}
	return ErrFull.Error()
}

func Same(s, t string) bool { return errors.New(s).Error() == errors.New(t).Error() }

func First(xs []int, s string) string {
	var first error
	for i, x := range xs {
		if x < 0 && first == nil {
			first = fmt.Errorf("%s %d: %w", s, i, put(x, s))
		}
	}
	if first == nil {
		return ""
	}
	return first.Error()
}

func Last(xs []int, s string) string {
	err := ErrFull
	for _, x := range xs {
		if e := put(x, s); e != nil {
			err = e
		}
	}
	return err.Error()
}

type Record struct {
	Failed  bool
	Message string
}

func save(err error) Record {
	if err == nil {
		return Record{}
	}
	return Record{true, err.Error()}
}

func (r Record) err() error {
	if !r.Failed {
		return nil
	}
	return errors.New(r.Message)
}

func RoundTrip(n int, s string) (string, bool) {
	r := save(put(n, s))
	back := save(r.err())
	return back.Message, back == r
}

type box struct {
	err error
	n   int
}

func (b *box) add(x int, s string) {
	if b.err != nil {
		return
	}
	if err := put(x, s); err != nil {
		b.err = fmt.Errorf("at %d: %w", b.n, err)
		return
	}
	b.n++
}

func Boxed(x, y int, s string) string {
	var b box
	b.add(x, s)
	b.add(y, s)
	if b.err != nil {
		return b.err.Error()
	}
	return strconv.Itoa(b.n)
}

func Panics(n int) string {
	if err := put(n, "p"); err != nil {
		panic(err.Error())
	}
	return "fine"
}

func Parse(s string) string {
	if _, err := strconv.Atoi(s); err != nil {
		return err.Error()
	}
	return ""
}

func ParsePlain(s string) string {
	if _, err := strconv.Atoi(s); err != nil {
		return errors.New("bad number " + s).Error()
	}
	return ""
}

func Percent(s string) string { return fmt.Errorf(s).Error() }

func Deferred(n int, s string) (out string) {
	err := put(n, s)
	defer func() {
		if err != nil {
			out += err.Error()
		}
	}()
	return "x"
}

type row struct {
	Name string
	Errs []error
}

// Go does not order rs[0].Name and the call of Error, which changes nothing.
func Quoted(names []string, n int) (bool, bool) {
	rs := make([]row, 0, len(names))
	for _, name := range names {
		rs = append(rs, row{Name: name})
	}
	if len(rs) == 0 {
		return false, false
	}
	err := fmt.Errorf("row %s: %d", rs[0].Name, n)
	return err.Error() == "row "+rs[0].Name+": 1", err.Error() == rs[0].Name
}

type counting struct{ Seen []int }

func (c counting) Error() string { c.Seen[0]++; return "counting" }

// Counted has a method that changes the element.
func Counted(seen []int) (string, int) {
	if len(seen) == 0 {
		return "", 0
	}
	own := []int{seen[0]}
	var err error = counting{own}
	return err.Error(), own[0]
}

func named(names []string) error { return fmt.Errorf("no %s", names[0]) }

// Called asks for the message in the statement that reads the element.
func Called(names []string) bool {
	return len(names) > 0 && named(names).Error() == "no "+names[0]
}

type press interface{ Pack(n int) error }

// Say has the message of an error from outside.
func Say(p press, n int) string {
	err := p.Pack(n)
	if err != nil {
		return fmt.Sprintf("%d: ", n) + err.Error()
	}
	return ""
}
