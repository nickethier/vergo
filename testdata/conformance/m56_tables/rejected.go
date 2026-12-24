package tables

// Every table below can change, or holds values that Vergo does not read from a
// table.

var written = [4]uint8{1, 2, 3, 4}

func Write(i int)             { written[i&3] = 9 }
func ReadWritten(i int) uint8 { return written[i&3] }

var replaced = [4]uint8{1, 2, 3, 4}

func Replace()                 { replaced = [4]uint8{} }
func ReadReplaced(i int) uint8 { return replaced[i&3] }

var started = [4]uint8{1, 2, 3, 4}

func init() { started[0] = 9 }

func ReadStarted(i int) uint8 { return started[i&3] }

var pointed = [4]uint8{1, 2, 3, 4}

func element() *uint8         { return &pointed[0] }
func ReadPointed(i int) uint8 { return pointed[i&3] }

var sliced = [4]uint8{1, 2, 3, 4}

func whole() []uint8         { return sliced[:] }
func ReadSliced(i int) uint8 { return sliced[i&3] }

var generic = [4]uint8{1, 2, 3, 4}

type box[T any] struct{ value T }

func (box[T]) set()           { generic[0] = 9 }
func ReadGeneric(i int) uint8 { return generic[i&3] }

var captured = [4]uint8{1, 2, 3, 4}

var change = func() { captured[0] = 9 }

func ReadCaptured(i int) uint8 { return captured[i&3] }

var field = [2]class{{1, 2, false}, {3, 4, true}}

func SetField()             { field[0].low = 9 }
func ReadField(i int) uint8 { return field[i&1].low }

func seed() uint8 { return 9 }

var computed = [4]uint8{1, seed(), 3, 4}

func ReadComputed(i int) uint8 { return computed[i&3] }

var wide = [4]uint16{1, 2, 3, 4}

func ReadWide(i int) uint16 { return wide[i&3] }

var long = [257]uint8{256: 1}

func ReadLong(i int) uint8 { return long[i&255] }
