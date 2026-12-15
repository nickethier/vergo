package dispatch

import "sort"

type Asc []byte
type Desc []byte

func (a Asc) Len() int            { return len(a) }
func (a Asc) Less(i, j int) bool  { return a[i] < a[j] }
func (a Asc) Swap(i, j int)       { a[i], a[j] = a[j], a[i] }
func (a Desc) Len() int           { return len(a) }
func (a Desc) Less(i, j int) bool { return a[i] > a[j] }
func (a Desc) Swap(i, j int)      { a[i], a[j] = a[j], a[i] }

func First(a []byte, reverse bool) bool {
	var x sort.Interface = Asc(a)
	if reverse {
		x = Desc(a)
	}
	return x.Less(0, 1)
}

func Size(boxed bool) int {
	var x sort.Interface
	if boxed {
		x = Asc(nil)
	}
	if x == nil {
		return 7
	}
	return x.Len()
}

func Invoke(boxed bool) int {
	var x sort.Interface
	if boxed {
		x = Asc(nil)
	}
	return x.Len()
}

func Write(a []byte)      { var x sort.Interface = Asc(a); x.Swap(0, 1) }
func Equal(a []byte) bool { var x sort.Interface = Asc(a); return x == x }
