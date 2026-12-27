// Package readall is Go's io.ReadAll for a bytes.Reader and for a strings.Reader,
// in a form that Vergo can read. The files bytes.go and strings.go are made from
// Go's own source. The test in this directory makes them again from the installed
// Go release, and fails if a single character differs.
//
// Vergo knows the bytes of a slice, but not its capacity: the room that is left in
// its array. ReadAll reads into this room. So a few places are changed. The
// functions still return the same bytes, for these reasons:
//
//   - ReadAll takes a reader of one of the two types, not any io.Reader. The call
//     r.Read then runs the method Read of that type, as it does in Go.
//   - A slice b has its capacity in a variable next to it. It is 512 at first,
//     which Go promises for make. For a later block, Go promises room for next
//     bytes, but it can make more, and releases differ in this. So the caller
//     chooses: caps has the capacity of the second block, of the third and so on.
//     A number that is missing or below next stands for exactly next. Whatever Go
//     chooses, some caps say the same, so a proof for all caps covers every choice.
//   - Read gets the size of the free room instead of the room itself, and returns
//     the bytes that it would copy there. ReadAll then appends them. They fit, so
//     append puts them exactly where Read would have put them.
//   - The list of full blocks holds texts, not slices. A text is a copy, and Go
//     never changes a block after it is in the list: b gets a new array before
//     the next Read.
//   - Names are changed because both readers are in one package here: the types,
//     the two functions ReadAll, and EOF.
//
// Everything else is as in Go: when to start a new block, how the blocks grow, and
// how they are joined at the end.
package readall

// Bytes calls io.ReadAll on a bytes.Reader with these three fields. It returns the
// bytes, the fields i and prevRune after the call, and the error.
func Bytes(s []byte, i int64, prevRune int, caps []int) ([]byte, int64, int, error) {
	r := &bytesReader{s, i, prevRune}
	b, err := readAllBytes(r, caps)
	return b, r.i, r.prevRune, err
}

// String is the same for a strings.Reader.
func String(s string, i int64, prevRune int, caps []int) ([]byte, int64, int, error) {
	r := &stringsReader{s, i, prevRune}
	b, err := readAllStrings(r, caps)
	return b, r.i, r.prevRune, err
}
