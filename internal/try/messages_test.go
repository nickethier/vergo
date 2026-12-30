package try

import (
	"strings"
	"testing"
)

// messageFiles has a message as protoc-gen-go writes it, and a small library in
// place of the one for Protobuf, so that the test needs no download.
var messageFiles = map[string]string{
	"go.mod":          "module example.org/pay\n\ngo 1.23\n\nrequire google.golang.org/protobuf v1.36.0\n\nreplace google.golang.org/protobuf => ./protobuf\n",
	"protobuf/go.mod": "module google.golang.org/protobuf\n\ngo 1.23\n",
	"protobuf/internal/impl/impl.go": `package impl

import "sync"

type MessageInfo struct{ Desc any; once sync.Mutex; next *MessageInfo }
type MessageState struct {
	_ [0]func()
	_ [0]sync.Mutex
	info *MessageInfo
}
type (
	SizeCache     = int32
	UnknownFields = []byte
)

var known = &MessageInfo{Desc: func() {}}

func init() { known.next = known }

// Use does what most methods of a message do first.
func (s *MessageState) Use() { s.info = known }
`,
	"protobuf/runtime/protoimpl/impl.go": `package protoimpl

import "google.golang.org/protobuf/internal/impl"

type (
	MessageState  = impl.MessageState
	SizeCache     = impl.SizeCache
	UnknownFields = impl.UnknownFields
)
`,
	"pb/order.pb.go": `package pb

import "google.golang.org/protobuf/runtime/protoimpl"

type Status int32

const (
	Status_UNKNOWN  Status = 0
	Status_PAID     Status = 1
	Status_REFUNDED Status = 40
)

type Item struct {
	state         protoimpl.MessageState ` + "`protogen:\"open.v1\"`" + `
	Sku           string ` + "`protobuf:\"bytes,1,opt,name=sku,proto3\"`" + `
	Cents         int64  ` + "`protobuf:\"varint,2,opt,name=cents,proto3\"`" + `
	unknownFields protoimpl.UnknownFields
	sizeCache     protoimpl.SizeCache
}

func (*Item) ProtoMessage() {}
func (x *Item) GetCents() int64 { if x != nil { x.state.Use(); return x.Cents }; return 0 }

type Order struct {
	state         protoimpl.MessageState ` + "`protogen:\"open.v1\"`" + `
	Id            string           ` + "`protobuf:\"bytes,1,opt,name=id,proto3\"`" + `
	Status        Status           ` + "`protobuf:\"varint,2,opt,name=status,proto3,enum=Status\"`" + `
	Items         []*Item          ` + "`protobuf:\"bytes,3,rep,name=items,proto3\"`" + `
	Extras        map[string]*Item ` + "`protobuf:\"bytes,4,rep,name=extras,proto3\"`" + `
	Limit         *int64           ` + "`protobuf:\"varint,5,opt,name=limit,proto3,oneof\"`" + `
	Parent        *Order           ` + "`protobuf:\"bytes,6,opt,name=parent,proto3\"`" + `
	// Types that are valid to be assigned to Payment:
	//
	//	*Order_Gift
	//	*Order_Voucher
	Payment       isOrder_Payment ` + "`protobuf_oneof:\"payment\"`" + `
	unknownFields protoimpl.UnknownFields
	sizeCache     protoimpl.SizeCache
}

func (x *Order) ProtoMessage() { x.state.Use() }

type isOrder_Payment interface{ isOrder_Payment() }
type Order_Gift struct{ Gift *Item ` + "`protobuf:\"bytes,7,opt,name=gift,proto3,oneof\"`" + ` }
type Order_Voucher struct{ Voucher string ` + "`protobuf:\"bytes,8,opt,name=voucher,proto3,oneof\"`" + ` }

func (*Order_Gift) isOrder_Payment()    {}
func (*Order_Voucher) isOrder_Payment() {}

type Closed struct {
	state          protoimpl.MessageState ` + "`protogen:\"opaque.v1\"`" + `
	xxx_hidden_Id  string ` + "`protobuf:\"bytes,1,opt,name=id\"`" + `
}

func (*Closed) ProtoMessage() {}
`,
	"till/till.go": `package till

import "example.org/pay/pb"

type Answer pb.Order

type Store interface{ Load(id string) (*pb.Order, error) }

// Boxed has the methods of a message, and is none.
type Boxed struct {
	*pb.Item
	note int8
}
`,
	"till/till_test.go": `package till

import (
	"unicode/utf8"

	"example.org/pay/pb"
)

func RuleNil(o *pb.Order) bool      { return o != nil }
func RuleItems(o *pb.Order) bool    { return o == nil || len(o.Items) < 2 || o.Items[1].Cents < 9 }
func RuleExtras(o *pb.Order) bool   { return o == nil || o.Extras["a"].GetCents() < 9 }
func RuleLimit(o *pb.Order) bool    { return o == nil || o.Limit == nil }
func RuleParent(o *pb.Order) bool   { return o == nil || o.Parent == nil || o.Parent.Status != pb.Status_REFUNDED }
func RuleGift(o *pb.Order) bool     { if o == nil { return true }; g, ok := o.Payment.(*pb.Order_Gift); return !ok || g.Gift.Cents < 3 }
func RuleVoucher(o *pb.Order) bool  { if o == nil { return true }; v, ok := o.Payment.(*pb.Order_Voucher); return !ok || v.Voucher == "" }
func RuleLoaded(s Store) bool       { o, err := s.Load("a"); return err != nil || o == nil || len(o.Items) == 0 }
func RuleBoxed(b Boxed) bool        { return b.note < 9 }
func RuleAnswerGift(a *Answer) bool {
	if a == nil || a.Status != pb.Status_PAID { return true }
	_, gift := a.Payment.(*pb.Order_Gift)
	return !gift
}
func RuleAnswerVoucher(a *Answer) bool {
	if a == nil || a.Status != pb.Status_PAID { return true }
	_, voucher := a.Payment.(*pb.Order_Voucher)
	return !voucher
}
func RuleClosed(c *pb.Closed) bool  { return true }

// What arrives in a message has no nil parts and only valid text.
func RuleReceived(o *pb.Order) bool {
	if o == nil {
		return true
	}
	o.ProtoMessage()
	for _, x := range o.Items {
		if x == nil || !utf8.ValidString(x.Sku) {
			return false
		}
	}
	for key, x := range o.Extras {
		if x == nil || !utf8.ValidString(key) || !utf8.ValidString(x.Sku) {
			return false
		}
	}
	switch p := o.Payment.(type) {
	case *pb.Order_Gift:
		return p != nil && p.Gift != nil
	case *pb.Order_Voucher:
		return p != nil && utf8.ValidString(p.Voucher)
	}
	return utf8.ValidString(o.Id)
}
`,
}

func TestMessages(t *testing.T) {
	dir := setup(t, messageFiles)
	results := tryAll(t, dir, "example.org/pay/till")
	for name, want := range map[string]string{
		"RuleNil":           "RuleNil(o=nil)",
		"RuleItems":         "RuleItems(o=&pb.Order{Items: []*pb.Item{&pb.Item{}, &pb.Item{Cents: 9}}})",
		"RuleExtras":        `RuleExtras(o=&pb.Order{Extras: map[string]*pb.Item{"a": &pb.Item{Cents: 9}}})`,
		"RuleLimit":         "RuleLimit(o=&pb.Order{Limit: &[]int64{0}[0]})",
		"RuleParent":        "RuleParent(o=&pb.Order{Parent: &pb.Order{Status: pb.Status_REFUNDED}})",
		"RuleGift":          "RuleGift(o=&pb.Order{Payment: &pb.Order_Gift{Gift: &pb.Item{Cents: 3}}})",
		"RuleVoucher":       `RuleVoucher(o=&pb.Order{Payment: &pb.Order_Voucher{Voucher: "a"}})`,
		"RuleLoaded":        "RuleLoaded(s=Store whose Load returns &pb.Order{Items: []*pb.Item{&pb.Item{}}}, nil)",
		"RuleBoxed":         "RuleBoxed(b=Boxed{note: 9})",
		"RuleAnswerGift":    "RuleAnswerGift(a=&Answer{Status: pb.Status_PAID, Payment: &pb.Order_Gift{Gift: &pb.Item{}}})",
		"RuleAnswerVoucher": "RuleAnswerVoucher(a=&Answer{Status: pb.Status_PAID, Payment: &pb.Order_Voucher{}})",
	} {
		if r := results[name]; r.Status != Broken || r.Failure.Unrepeatable || r.Call() != want {
			t.Errorf("%s: %+v %+v, want %s", name, r, r.Failure, want)
		} else if len(r.Zeroed) != 0 {
			t.Errorf("%s: names fields of the library: %s", name, r.Zeroed)
		}
	}
	if r := results["RuleReceived"]; r.Status != Passed {
		t.Errorf("RuleReceived: %+v %+v", r, r.Failure)
	}
	if r := results["RuleClosed"]; r.Status != Unsupported || !strings.Contains(r.Message, "opaque API") {
		t.Errorf("RuleClosed: %+v", r)
	}
	if saved := saveAll(t, dir, "./till", results); len(saved) != 11 {
		t.Errorf("saved %d tests", len(saved))
	}
}
