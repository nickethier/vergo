package shop

func RuleGiftPriceNotNegative(o GiftOptions) bool {
	cents, minutes := GiftPrice(o)
	return cents >= 0 && minutes >= 1
}

func RuleGiftPaperPrice(paper bool) bool {
	var o GiftOptions
	want := 0
	if paper {
		o, want = GiftPaper, 150
	}
	cents, _ := GiftPrice(o)
	return cents == want
}

func RuleGiftBoxHidesBag(bag bool) bool {
	o := GiftBox
	if bag {
		o |= GiftBag
	}
	cents, _ := GiftPrice(o)
	return cents == 400
}

func RuleGiftCheap(o GiftOptions) bool {
	cents, _ := GiftPrice(o)
	return cents <= 4000
}

func RuleGiftCodesCutOff(shelf byte) bool {
	codes, err := GiftCodes([]byte{shelf})
	return err != nil && len(codes) == 0
}

func RuleGiftShelfEmpty(shelf byte) bool {
	codes, err := GiftCodes([]byte{shelf, 0})
	return err == nil && len(codes) == 0
}
