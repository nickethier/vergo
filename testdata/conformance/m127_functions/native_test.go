package registries

import "testing"

// TestRegistries pins what Go does in the functions of this package, also where
// Vergo refuses them.
func TestRegistries(t *testing.T) {
	check := func(name string, got, want any) {
		t.Helper()
		if got != want {
			t.Errorf("%s: got %v, want %v", name, got, want)
		}
	}
	panics := func(f func()) (yes bool) {
		defer func() { yes = recover() != nil }()
		f()
		return false
	}
	check("Fee", Fee(5, false, false), 6)
	check("Fee", Fee(5, true, true), 7)
	check("Shared", Shared(4, true), 9000+100+8+2)
	check("Shared", Shared(4, false), 8101)
	check("Backward", Backward(4, true), 9)
	check("Unit", Unit("next", 4), 5)
	check("Unit", Unit("none", 4), -2)
	check("Unit", Unit("", 4), -1)
	check("Missing", panics(func() { Missing("none", 1) }) && panics(func() { Missing("", 1) }), true)
	for x, want := range map[int]int{200: 190, 3: 8, 4: 13, -4: -8, -3: -3} {
		got, _ := Judge(x)
		check("Judge", got, want)
	}
	check("Wrapped", Wrapped(3, 100, true), 173)
	check("Wrapped", Wrapped(3, 5, false), 52)
	check("Called", Called("add", "add", 7), 8)
	check("Called", Called("b", "b", 7), 14)
	check("Called", Called("c", "b", 7), 0)
	check("Fallback", Fallback(5, true)+Fallback(5, false), 20)

	// The two lists share the place of the last function.
	check("Overwritten", Overwritten(1), 27*3)
	check("Grows", Grows(1, 3), 4)
	check("Renamed", Renamed("b", 1), 2)
	check("Changed", Changed(4), 8)
	Install(1)
	check("Changed", Changed(4), 5)
	check("Lent", Lent(4), 10)
}
