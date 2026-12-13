package pageoracle

import (
	"encoding/json"
	"fmt"
	"math"
	"math/rand"
	"strconv"
	"testing"
)

type header struct {
	Ticket uint64
	Mark   uint16
	Stamp  uint16
	Span   uint32
}

type observation struct {
	Header        header
	Parcel        [7]uint64
	RotatedParcel [7]uint64
}

type parcelMethods interface {
	IsStart() bool
	IsMiddle() bool
	IsFinish() bool
	IsIndex() bool
	IsKnown() bool
	Code() Marker
	Sequence() uint16
}

func word(b bool) uint64 {
	if b {
		return 1
	}
	return 0
}

func results(p parcelMethods) [7]uint64 {
	return [7]uint64{
		word(p.IsStart()), word(p.IsMiddle()), word(p.IsFinish()), word(p.IsIndex()), word(p.IsKnown()),
		uint64(p.Code()), uint64(p.Sequence()),
	}
}

func observe(h header) observation {
	p := Parcel{Stamp: h.Stamp, Mark: Marker(h.Mark), Span: h.Span, Ticket: Ticket(h.Ticket)}
	r := RotatedParcel{Mark: Marker(h.Mark), Ticket: Ticket(h.Ticket), Stamp: h.Stamp, Span: h.Span}
	return observation{h, results(&p), results(&r)}
}

// This specification deliberately uses literals independent of the classifier
// constants.
func checkObservation(t *testing.T, o observation) {
	t.Helper()
	flag := o.Header.Mark
	want := [7]uint64{
		word(flag == 0x01), word(flag == 0x02), word(flag == 0x04), word(flag == 0x10),
		word(flag == 0x01 || flag == 0x02 || flag == 0x04 || flag == 0x10),
		uint64(flag), uint64(o.Header.Stamp),
	}
	if o.Parcel != want || o.RotatedParcel != want {
		t.Fatalf("header %+v: want %v, got Parcel %v and RotatedParcel %v", o.Header, want, o.Parcel, o.RotatedParcel)
	}
}

func TestNativePageOracle(t *testing.T) {
	for flag := range 1 << 16 {
		checkObservation(t, observe(header{Ticket: math.MaxUint64, Mark: uint16(flag), Stamp: math.MaxUint16, Span: math.MaxUint32}))
	}

	flags := []uint16{0, 1, 3, 5, 6, 7, 9, 0x11, 0x12, 0x14, 0x17, 32767, 32768, 65534, 65535}
	for bit := range 16 {
		flags = append(flags, 1<<bit)
	}
	random := rand.New(rand.NewSource(79))
	randomHeader := func(flag uint16) header {
		return header{Ticket: random.Uint64(), Mark: flag, Stamp: uint16(random.Uint32()), Span: random.Uint32()}
	}
	var corpus []observation
	for _, flag := range flags {
		corpus = append(corpus,
			observe(header{Mark: flag}),
			observe(header{Ticket: math.MaxUint64, Mark: flag, Stamp: math.MaxUint16, Span: math.MaxUint32}),
			observe(randomHeader(flag)),
		)
	}
	for range 24 {
		corpus = append(corpus, observe(randomHeader(uint16(random.Uint32()))))
	}
	for _, o := range corpus {
		checkObservation(t, o)
	}
	data, err := json.Marshal(corpus)
	if err != nil {
		t.Fatal(err)
	}
	fmt.Printf("page-oracle/%d/: %s\n", strconv.IntSize, data)
}
