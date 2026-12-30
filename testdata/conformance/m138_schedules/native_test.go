package schedules

import (
	"slices"
	"testing"
)

// TestSchedules pins what Go does in the functions of this package, also where
// Vergo refuses them.
func TestSchedules(t *testing.T) {
	check := func(name string, got, want any) {
		t.Helper()
		if got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	pair := func(a, b int) [2]int { return [2]int{a, b} }
	check("NextRun", pair(NextRun(5, 20), NextRun(0, 20)), [2]int{25, -1})
	check("NextOf", pair(NextOf(true, 2, 9, 4)), [2]int{8, 2})
	check("NextOf", pair(NextOf(false, 2, 9, 4)), [2]int{6, 0})
	check("NextOf", pair(NextOf(true, 9, 2, 4)), [2]int{-1, 0})
	check("Minutes", pair(Minutes(1, 5)), [2]int{65 + 750, 2})
	check("Reminders", pair(Reminders(0)), [2]int{3, 4})
	check("Counted", Counted(), 1110111)
	check("FirstProblem", FirstProblem(0, 0, 9)+" "+FirstProblem(2, 5, 9)+" "+FirstProblem(1, 5, 9), "size tries ")
	check("PlaceOf", PlaceOf(8, 2, 5, 0)*100+PlaceOf(8, 2, 5, 1)*10+PlaceOf(8, 2, 5, 2), 285)
	check("Sorted", slices.Equal(Sorted([]int{3, 1, 2, 1}), []int{1, 1, 2, 3}), true)
	check("Joined", slices.Equal(Joined([]int{1, 2}, []int{3}), []int{1, 2, 3}), true)
	ends := ""
	for _, end := range []string{"", "z", "\x00"} {
		from, to := KeyRange("a\xff", []byte("k"), []byte(end))
		ends += string(from) + "-" + string(to) + ","
	}
	check("KeyRange", ends, "a\xffk-,a\xffk-a\xffz,a\xffk-b\x00,")
	check("Without", slices.Equal(Without([]int{1, 1, 2, 1}, 1), []int{2}), true)
	check("SortedFrom", slices.Equal(SortedFrom([]int{9, 8}, 1), []int{9, 4, 5, 8}), true)
	raised, err := Raised([]int{1, 2}, 2)
	check("Raised", err == nil && slices.Equal(raised, []int{2, 3}), true)
	raised, err = Raised([]int{1, 2}, 1)
	check("Raised", raised == nil && err == errLimit, true)
	types, ok := RecordTypes([]byte{0, 1, 0x41, 1, 2, 0, 0x80})
	check("RecordTypes", ok && slices.Equal(types, []uint16{1, 7, 264}), true)
	check("Surcharge", pair(Surcharge(1|2|64|2048, 50)), [2]int{1020, 2})
	check("Surcharge", pair(Surcharge(4095, 1000)), [2]int{2965, 8})
	id, code, questions := Answered(4, 2, []string{"a", "b"})
	check("Answered", id == 4 && code == 2 && slices.Equal(questions, []string{"a"}), true)
	check("SameMessage", pair(SameMessage(4, 9)), [2]int{5, 9})
	id, notes := Parsed(4, 3)
	check("Parsed", id == 6 && slices.Equal(notes, []int{0, 10, 20, 3, 7}), true)
	id, notes = Parsed(4, 1)
	check("Parsed", id == 6 && slices.Equal(notes, []int{0, 1, 7}), true)

	check("SharedPlan", SharedPlan(1, 1), 26)
	check("Nested", Nested(2, 3), 5)
	check("SecondAppend", SecondAppend(0), 55) // The second append overwrote the 4.
	check("ChangedLater", ChangedLater(0), 9)
	check("SetBySelf", SetBySelf(3), 5) // The function saw the new xs[1].
	a, b := SharedRoom(3)
	check("SharedRoom", pair(a[2], b[2]), [2]int{20, 20})
	check("SharedNotes", SharedNotes(1, 2), 2)
	check("MaybeNil", pair(MaybeNil(4), MaybeNil(-4)), [2]int{5, -1})
}
