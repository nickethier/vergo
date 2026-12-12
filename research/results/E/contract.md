# E observation rules

1. K5 requires a fresh non-nil result with length and capacity equal to the original length, doubled elements modulo 2^64, no input changes or outward references except the result. Returned writes must leave input backing cells unchanged. No distinct address requirement for empty results.
2. K6 increments the designated non-nil cell modulo 2^64, then reads the designated non-nil cell. Preserve every other cell.
3. K7 writes 9 to the next cell iff spare capacity exists. A discarded fresh allocation is unobservable. Read b[0] afterwards or panic for zero length. Preserve earlier writes across panic.
4. Observations use sequential Go without concurrent observers, resource exhaustion, unsafe or reflection.
