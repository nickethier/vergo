package composites

type Lane interface{ ~uint8 | ~uint16 }
type Block[T Lane] [2]T

func Dot[A ~[2]T, T Lane](a, b A) T {
	return a[0]*b[0] + a[1]*b[1]
}

func Norm[T Lane](a Block[T]) T {
	return Dot[Block[T], T](a, a)
}

func Energy(a Block[uint8], b Block[uint16]) uint32 {
	return uint32(Norm(a)) + uint32(Norm(b))
}

// Erasing this unsupported type argument would leave *T in the evidence
// even though it contributes nothing to the array layout.
type Tagged[T any] [2]uint16

func Phantom[T any](a Tagged[*T]) uint16 {
	return Dot[Tagged[*T], uint16](a, a)
}
