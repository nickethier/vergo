package shop

import "strings"

func RuleVoucherCodeLength(v Voucher) bool { return len(v.Code()) == 16 }

func RuleVoucherCodePlain(v Voucher) bool { return !strings.Contains(v.Code(), "/") }

func RuleVoucherLinkOfShop(v Voucher, shop string) bool {
	return strings.HasPrefix(v.Link(shop), shop+"/")
}

func RuleVoucherLinkLength(v Voucher, shop string) bool { return len(v.Link(shop)) == len(shop)+17 }

func RuleVoucherNeverStartsWithZ(v Voucher) bool { return !strings.HasPrefix(v.Code(), "Z") }

func RuleVoucherNeedsSpace(v Voucher, n uint8) bool {
	return (v.WriteCode(make([]byte, n)) == nil) == (n == 16)
}
