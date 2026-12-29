package shop

import "errors"

// Voucher is the number of a gift voucher.
type Voucher [10]byte

// voucherLetters leaves out letters that look like others.
const voucherLetters = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"

var errVoucherSpace = errors.New("a voucher code has 16 letters")

// WriteCode writes five bits of the number into each letter.
func (v Voucher) WriteCode(to []byte) error {
	if len(to) != 16 {
		return errVoucherSpace
	}
	to[0] = voucherLetters[v[0]>>3]
	to[1] = voucherLetters[(v[0]&7)<<2|v[1]>>6]
	to[2] = voucherLetters[(v[1]&62)>>1]
	to[3] = voucherLetters[(v[1]&1)<<4|v[2]>>4]
	to[4] = voucherLetters[(v[2]&15)<<1|v[3]>>7]
	to[5] = voucherLetters[(v[3]&124)>>2]
	to[6] = voucherLetters[(v[3]&3)<<3|v[4]>>5]
	to[7] = voucherLetters[v[4]&31]
	to[8] = voucherLetters[v[5]>>3]
	to[9] = voucherLetters[(v[5]&7)<<2|v[6]>>6]
	to[10] = voucherLetters[(v[6]&62)>>1]
	to[11] = voucherLetters[(v[6]&1)<<4|v[7]>>4]
	to[12] = voucherLetters[(v[7]&15)<<1|v[8]>>7]
	to[13] = voucherLetters[(v[8]&124)>>2]
	to[14] = voucherLetters[(v[8]&3)<<3|v[9]>>5]
	to[15] = voucherLetters[v[9]&31]
	return nil
}

func (v Voucher) Code() string {
	to := make([]byte, 16)
	_ = v.WriteCode(to)
	return string(to)
}

// Link is the page where a shop shows the voucher.
func (v Voucher) Link(shop string) string { return shop + "/" + v.Code() }
