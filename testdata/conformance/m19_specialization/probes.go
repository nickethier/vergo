package specialization

type Octet uint8
type Code uint8
type Word uint16
type Words []Word

func At[S ~[]E, E any](xs S, index int) E {
	return xs[index]
}

func Twin[T ~uint8 | ~uint16](x T) T    { return x + x }
func Forward[T ~uint8 | ~uint16](x T) T { return Twin(x) }

func Mixed(x Octet, y Word) uint16 {
	return uint16(Forward(x)) + uint16(Forward(y))
}

func SameWidth(x Octet, y Code) uint8 {
	return uint8(Twin(x)) + uint8(Twin(y))
}

type Flag bool
type Count uint64
type Counts map[Flag]Count

func Lookup[M ~map[K]V, K comparable, V any](m M, k K) (V, bool) {
	v, ok := m[k]
	return v, ok
}

func Find[S ~[]E, E comparable](xs S, needle E) int {
	for i, v := range xs {
		if v == needle {
			return i
		}
	}
	return -1
}

func Increment[K ~bool, V ~uint16 | ~uint64](m map[K]V, key K) {
	m[key]++
}

// The default uint64 specialization should be discoverable just like Plain.
func Generic[T ~uint16 | ~uint64](m map[bool]T) T { return m[true] }
func Plain(m map[bool]uint64) uint64              { return m[true] }
func Narrow[T ~uint16](m map[bool]T) T            { return m[true] }
