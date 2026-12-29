package shop

import "errors"

// GiftOptions has a bit for each thing that a customer can choose for a gift.
type GiftOptions uint16

const (
	GiftPaper GiftOptions = 1 << iota
	GiftRibbon
	GiftNote
	GiftBox
	GiftBag
	GiftConfetti
	GiftCandle
	GiftFlowers
	GiftChocolate
	GiftBalloon
	GiftPhoto
	GiftDelivery
)

// GiftPrice adds up what the options cost, in cents.
func GiftPrice(o GiftOptions) (cents, minutes int) {
	price, work := 0, 1
	if o&GiftPaper != 0 {
		price += 150
		work += 2
	}
	if o&GiftRibbon != 0 {
		price += 80
		work++
	}
	if o&GiftNote != 0 {
		price += 250
	}
	if o&GiftBox != 0 {
		price += 400
		work += 3
	}
	if o&GiftBag != 0 && o&GiftBox == 0 {
		price += 120
	}
	if o&GiftConfetti != 0 {
		price += 90
	}
	if o&GiftCandle != 0 {
		price += 300
	}
	if o&GiftFlowers != 0 {
		price += 1200
		work += 5
	}
	if o&GiftChocolate != 0 {
		price += 600
	}
	if o&GiftBalloon != 0 {
		price += 200
		work += 2
	}
	if o&GiftPhoto != 0 {
		price += 350
		work += 4
	}
	if o&GiftDelivery != 0 {
		price += 500
	}
	return price, work
}

var errGiftCodes = errors.New("the gift codes are cut off")

// GiftCodes reads the chosen gifts from groups of a shelf, a length and that many
// bytes. Each bit of a byte stands for one gift.
func GiftCodes(data []byte) ([]uint16, error) {
	var codes []uint16
	at := 0
	for at < len(data) {
		if at+2 > len(data) {
			return codes, errGiftCodes
		}
		shelf, length := int(data[at]), int(data[at+1])
		at += 2
		if at+length > len(data) {
			return codes, errGiftCodes
		}
		for i, b := range data[at : at+length] {
			if b&0x80 != 0 {
				codes = append(codes, uint16(shelf*256+i*8))
			}
			if b&0x40 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+1))
			}
			if b&0x20 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+2))
			}
			if b&0x10 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+3))
			}
			if b&0x08 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+4))
			}
			if b&0x04 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+5))
			}
			if b&0x02 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+6))
			}
			if b&0x01 != 0 {
				codes = append(codes, uint16(shelf*256+i*8+7))
			}
		}
		at += length
	}
	return codes, nil
}
