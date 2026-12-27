package shop

import "fmt"

// Supplier is code from outside that returns lists and other suppliers.
type Supplier interface {
	Offers(sku string) []SupplierOffer
	Certificate() []byte
	Partner() Supplier
}

type SupplierOffer struct {
	Name  string
	Cents int
	Sizes []string
}

// BestOffer returns the lowest price above zero, or zero if there is none.
func BestOffer(s Supplier, sku string) int {
	best := 0
	for _, o := range s.Offers(sku) {
		if o.Cents > 0 && (best == 0 || o.Cents < best) {
			best = o.Cents
		}
	}
	return best
}

// BestOfTwo also asks the partner of a supplier.
func BestOfTwo(s Supplier, sku string) int {
	best := BestOffer(s, sku)
	if p := s.Partner(); p != nil {
		if n := BestOffer(p, sku); n > 0 && (best == 0 || n < best) {
			best = n
		}
	}
	return best
}

// Certified is what a supplier and a stored file have in common.
type Certified interface{ Certificate() []byte }

type StoredCertificate struct{ Bytes []byte }

func (c StoredCertificate) Certificate() []byte { return c.Bytes }

// FirstCertificate returns the length of the first one that is not empty.
func FirstCertificate(all []Certified) int {
	for _, c := range all {
		if b := c.Certificate(); len(b) > 0 {
			return len(b)
		}
	}
	return 0
}

// SupplierNames copies the names from a list that the supplier may keep.
func SupplierNames(s Supplier, sku string) []string {
	var names []string
	for _, o := range s.Offers(sku) {
		if len(o.Sizes) > 0 {
			names = append(names, o.Name)
		}
	}
	return names
}

func OrderDate(year, month, day int) string {
	return fmt.Sprintf("%04d-%02d-%02d", year, month, day)
}

func OrderFile(shop string, n uint32) string { return fmt.Sprintf("%s-%06d.txt", shop, n) }
