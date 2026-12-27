package shop

// Waiting is a queue of customers for an article that is sold out. Next is
// behind this one.
type Waiting struct {
	Customer string
	Units    int
	Next     *Waiting
}

func (w *Waiting) Len() int {
	count := 0
	for ; w != nil; w = w.Next {
		count++
	}
	return count
}

// Has reports whether the customer is in the queue.
func (w *Waiting) Has(customer string) bool {
	for ; w != nil; w = w.Next {
		if w.Customer == customer {
			return true
		}
	}
	return false
}

// Join returns the queue with one more customer at the end.
func (w *Waiting) Join(customer string, units int) *Waiting {
	if w == nil {
		return &Waiting{Customer: customer, Units: units}
	}
	return &Waiting{w.Customer, w.Units, w.Next.Join(customer, units)}
}

// Leave returns the queue without the customer.
func (w *Waiting) Leave(customer string) *Waiting {
	if w == nil {
		return nil
	}
	if w.Customer == customer {
		return w.Next.Leave(customer)
	}
	return &Waiting{w.Customer, w.Units, w.Next.Leave(customer)}
}

// Aisle is an article in a tree that is sorted by the codes of the articles.
type Aisle struct {
	Code        int
	Lower, More *Aisle
}

func (s *Aisle) Count() int {
	if s == nil {
		return 0
	}
	return s.Lower.Count() + 1 + s.More.Count()
}

// Levels is the number of articles on the longest way down.
func (s *Aisle) Levels() int {
	if s == nil {
		return 0
	}
	return 1 + max(s.Lower.Levels(), s.More.Levels())
}

func (s *Aisle) Holds(code int) bool {
	for s != nil && s.Code != code {
		if code < s.Code {
			s = s.Lower
		} else {
			s = s.More
		}
	}
	return s != nil
}

func (s *Aisle) Put(code int) *Aisle {
	switch {
	case s == nil:
		return &Aisle{Code: code}
	case code < s.Code:
		return &Aisle{s.Code, s.Lower.Put(code), s.More}
	case code > s.Code:
		return &Aisle{s.Code, s.Lower, s.More.Put(code)}
	}
	return s
}

// Orders is the number of orders in which n parcels can go out.
func Orders(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Orders(n-1)
}

// BoxSize is the largest box that packs both numbers of units exactly.
func BoxSize(a, b int) int {
	if b == 0 {
		return a
	}
	return BoxSize(b, a%b)
}
