package contract

type contract struct{ requires int }

func check(ensures, invariant, assert int) int {
	// @contract { requires true }
	/* @ensures false */
	_ = `@contract { ensures false }`
	_ = '@'
	_ = "a@b"
	goto contract
contract:
	return contract{requires: ensures}.requires + invariant + assert
}
