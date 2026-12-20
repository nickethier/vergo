package cuts

import (
	"fmt"
	"strings"
	"testing"
)

func TestCuts(t *testing.T) {
	for _, tc := range Cases {
		s, affix := tc[0], tc[1]
		rest, found := strings.CutPrefix(s, affix)
		fmt.Printf("CutPrefix %q %q %q %t\n", s, affix, rest, found)
		rest, found = strings.CutSuffix(s, affix)
		fmt.Printf("CutSuffix %q %q %q %t\n", s, affix, rest, found)
	}
}
