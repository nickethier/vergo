package tables

import "fmt"

// Each of these tables could change, so no function can use it as a constant.

type elementTable struct{ rows []elementRow }

type elementRow struct{ low, high int }

var element = &elementTable{[]elementRow{{1, 2}, {5, 9}}}

func Element(n int) { element.rows[0].low = n }

func ReadElement(n int) int { return element.rows[0].low + n }

type fieldTable struct{ rows []fieldRow }

type fieldRow struct{ low, high int }

var field = &fieldTable{[]fieldRow{{1, 2}, {5, 9}}}

func setField(t *fieldTable) { t.rows = nil }

func Field() { setField(field) }

func ReadField(n int) int { return field.rows[0].low + n }

type pointerTable struct{ rows []pointerRow }

type pointerRow struct{ low, high int }

var pointer = &pointerTable{[]pointerRow{{1, 2}, {5, 9}}}

func Pointer(n int) {
	p := &pointer.rows[0].high
	*p = n
}

func ReadPointer(n int) int { return pointer.rows[0].low + n }

type appendedTable struct{ rows []appendedRow }

type appendedRow struct{ low, high int }

var appended = &appendedTable{[]appendedRow{{1, 2}, {5, 9}}}

func Append(n int) { _ = append(appended.rows[:0], appendedRow{n, n}) }

func ReadAppend(n int) int { return appended.rows[0].low + n }

type copiedTable struct{ rows []copiedRow }

type copiedRow struct{ low, high int }

var copied = &copiedTable{[]copiedRow{{1, 2}, {5, 9}}}

func Copy(rows []copiedRow) { copy(copied.rows, rows) }

func ReadCopy(n int) int { return copied.rows[0].low + n }

type returnedTable struct{ rows []returnedRow }

type returnedRow struct{ low, high int }

var returned = &returnedTable{[]returnedRow{{1, 2}, {5, 9}}}

func Return() *returnedTable { return returned }

func ReadReturn(n int) int { return returned.rows[0].low + n }

type wrappedTable struct{ rows []wrappedRow }

type wrappedRow struct{ low, high int }

var wrapped = &wrappedTable{[]wrappedRow{{1, 2}, {5, 9}}}

func Wrap() struct{ rows []wrappedRow } { return struct{ rows []wrappedRow }{wrapped.rows} }

func ReadWrap(n int) int { return wrapped.rows[0].low + n }

type printedTable struct{ rows []printedRow }

type printedRow struct{ low, high int }

var printed = &printedTable{[]printedRow{{1, 2}, {5, 9}}}

func Print() { fmt.Println(printed) }

func ReadPrint(n int) int { return printed.rows[0].low + n }

type genericTable struct{ rows []genericRow }

type genericRow struct{ low, high int }

var generic = &genericTable{[]genericRow{{1, 2}, {5, 9}}}

func first[T any](rows []T, row T) { rows[0] = row }

func Generic(n int) { first(generic.rows, genericRow{n, n}) }

func ReadGeneric(n int) int { return generic.rows[0].low + n }

type calledTable struct{ rows []calledRow }

type calledRow struct{ low, high int }

var called = &calledTable{[]calledRow{{1, 2}, {5, 9}}}

func Callback(use func(*calledTable)) { use(called) }

func ReadCallback(n int) int { return called.rows[0].low + n }

type rangedTable struct{ rows []rangedRow }

type rangedRow struct{ low, high int }

var ranged = &rangedTable{[]rangedRow{{1, 2}, {5, 9}}}

func Range() {
	for i := range ranged.rows {
		ranged.rows[i].high++
	}
}

func ReadRange(n int) int { return ranged.rows[0].low + n }

type convertedTable struct{ rows []convertedRow }

type convertedRow struct{ low, high int }

var converted = &convertedTable{[]convertedRow{{1, 2}, {5, 9}}}

type otherRow convertedRow

func Convert() { (*otherRow)(&converted.rows[0]).low++ }

func ReadConvert(n int) int { return converted.rows[0].low + n }

type lateTable struct{ rows []lateRow }

type lateRow struct{ low, high int }

var late = &lateTable{[]lateRow{{1, 2}, {5, 9}}}

func init() { late.rows[1] = lateRow{} }

func ReadLate(n int) int { return late.rows[0].low + n }

type weights struct{ of []int }

// A slice of numbers has no type of its own, so Vergo cannot see who writes it.
var numbers = &weights{[]int{1, 2, 3}}

func ReadNumbers() int { return numbers.of[1] }

var choose = &tariff{name: "chosen", bands: make([]band, 2)}

// ReadMade reads a table that its declaration does not spell out.
func ReadMade(weight int) (int, bool) { return fee(choose.bands, weight) }

// Chosen depends on which table is passed.
func Chosen(weight int, letter bool) (int, bool) {
	t := parcels
	if letter {
		t = letters
	}
	return t.paid(weight)
}

// Changed passes a slice with a computed start.
func Changed(weight, from int) (int, bool) { return fee(parcels.bands[from:], weight) }

var others = []plan{{"other", [2]int{3, 4}}}

func either(name string, other bool) *plan {
	if other {
		return &others[0]
	}
	return find(plans, name)
}

// TwoTables reads a pointer into one of two tables.
func TwoTables(name string, other bool) int {
	if p := either(name, other); p != nil {
		return p.limits[0]
	}
	return 0
}

// Compare compares two pointers.
func Compare(a, b string) bool { return find(plans, a) == find(plans, b) }

// Merged compares pointers after a branch.
func Merged(a string, other bool) bool {
	p := find(plans, a)
	if other {
		p = find(others, a)
	}
	q := find(plans, a)
	if a == "" {
		q = find(others, "x")
	}
	return p == q
}

// Passed returns such a pointer from another function.
func Passed(name string) int { return again(name).limits[0] }

func again(name string) *plan { return find(plans, name) }

// Kind uses two computed indexes.
func Kind(name string, kind int) int { return find(plans, name).limits[kind] }

type seat struct{ price int }

var seats = []seat{{1}, {2}}

func cheapest(seats []seat) *seat { return &seats[0] }

func Raise() { cheapest(seats).price++ }

func ReadRaised(i int) int { return cheapest(seats).price + i }

var names = []string{"a", "b"}

func rename(names []string) { names[0] = "c" }

func Rename() { rename(names) }

func ReadRenamed(name string) bool { return among(names, name) }
