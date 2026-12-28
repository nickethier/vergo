package shop

func RuleBestOfferNotNegative(s Supplier, sku string) bool { return BestOffer(s, sku) >= 0 }

func RuleBestOfTwoNotNegative(s Supplier, sku string) bool { return BestOfTwo(s, sku) >= 0 }

func RuleBestOfferSame(s Supplier, sku string) bool {
	return BestOffer(s, sku) == BestOffer(s, sku)
}

func RulePartnerHasOffers(s Supplier, sku string) bool {
	return len(s.Partner().Offers(sku)) >= 0
}

func RuleFirstCertificate(b []byte) bool {
	return FirstCertificate([]Certified{StoredCertificate{b}}) == len(b)
}

func RuleSupplierNamesFew(s Supplier, sku string) bool {
	offers := s.Offers(sku)
	return len(offers) == 0 || len(SupplierNames(s, sku)) <= len(offers)
}

func RuleOrderDateLength(year, month, day int) bool {
	return len(OrderDate(year, month, day)) >= 10
}

func RuleOrderDateFixed(year, month, day int) bool {
	return len(OrderDate(year, month, day)) == 10
}

func RuleOrderFilesDiffer(shop string, a, b uint32) bool {
	return a == b || OrderFile(shop, a) != OrderFile(shop, b)
}
