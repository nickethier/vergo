package shop

import "strings"

func namesKind(kind string) bool { return kind != "" && !strings.Contains(kind, "/") }

func RuleRecordKeyReadsBack(kind, id string) bool {
	k, i, err := ParseRecordKey(RecordKey(kind, id))
	return !namesKind(kind) || id == "" || err == nil && k == kind && i == id
}

// A kind with a slash is cut too early.
func RuleRecordKeyReadsAnyKind(kind, id string) bool {
	k, _, err := ParseRecordKey(RecordKey(kind, id))
	return err != nil || k == kind
}

func RuleRecordKeyRebuilt(key string) bool {
	kind, id, err := ParseRecordKey(key)
	return err != nil || RecordKey(kind, id) == key
}

func RuleRecordKeyNeedsKind(id string) bool {
	_, _, err := ParseRecordKey("/" + id)
	return err != nil
}

func RuleRecordKeyNeedsSlash(key string) bool {
	_, _, err := ParseRecordKey(key)
	return strings.Contains(key, "/") || err != nil
}

func RuleRecordKeyOfVoucher(v Voucher) bool {
	kind, id, err := ParseRecordKey(RecordKey("voucher", v.Code()))
	return err == nil && kind == "voucher" && id == v.Code()
}

func RuleStorePlaceReadsBack(p StorePlace) bool {
	got, ok := ParseStorePlace(p.String())
	return !namesKind(p.Hall) || !namesKind(p.Aisle) || p.Number == "" || ok && got == p
}

func RuleTillKeepsPort(host, port string) bool {
	h, p := TillAddress(host + ":" + port)
	return strings.Contains(host, ":") || h == host && p == port
}

func RuleTillDefaultPort(host string) bool {
	h, p := TillAddress(host)
	return strings.Contains(host, ":") || h == host && p == "80"
}

func RuleStaffIDReadsBack(id string) bool {
	got, ok := StaffID("staff:" + id)
	return id == "" || ok && got == id
}

func RuleStaffIDOtherKind(id string) bool { _, ok := StaffID("guest:" + id); return !ok }
