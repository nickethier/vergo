package try

import (
	"fmt"
	"math/big"
)

// NoFailure says in a sentence how well a rule without a failing input was
// tested.
func NoFailure(tried, early int) string {
	text := fmt.Sprintf("No failing input in %d tries.", tried)
	switch rest := tried - early; {
	case !Barely(tried, early):
	case rest == 0:
		text += " But all of them ended at an early return true, so the rest of the rule was never checked."
	case rest == 1:
		text += " But only 1 of them got past an early return true."
	default:
		text += fmt.Sprintf(" But only %d of them got past an early return true.", rest)
	}
	return text
}

// Note describes an integer next to a type limit, which people rarely
// recognize on sight. It is empty for other values.
func (in Input) Note() string {
	x, ok := new(big.Int).SetString(in.Value, 10)
	if !ok {
		return ""
	}
	for _, bits := range []uint{64, 32} {
		one := big.NewInt(1)
		for _, limit := range []struct {
			name  string
			value *big.Int
		}{
			{fmt.Sprintf("the largest uint%d", bits), new(big.Int).Sub(new(big.Int).Lsh(one, bits), one)},
			{fmt.Sprintf("the largest int%d", bits), new(big.Int).Sub(new(big.Int).Lsh(one, bits-1), one)},
			{fmt.Sprintf("the smallest int%d", bits), new(big.Int).Neg(new(big.Int).Lsh(one, bits-1))},
		} {
			distance := new(big.Int).Sub(x, limit.value)
			switch {
			case distance.Sign() == 0:
				return limit.name
			case new(big.Int).Abs(distance).Cmp(big.NewInt(1000)) > 0:
			case distance.Sign() < 0:
				return fmt.Sprintf("%s minus %d", limit.name, new(big.Int).Neg(distance))
			default:
				return fmt.Sprintf("%s plus %d", limit.name, distance)
			}
		}
	}
	return ""
}
