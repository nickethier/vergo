package words16

import (
	"fmt"
	"strconv"
	"testing"
)

func TestNativeOracle(t *testing.T) {
	fmt.Printf("bits: %d\n", strconv.IntSize)
	for _, code := range []Reading{0, 1, 32767, 32768, 65535} {
		h := Header{Epoch: 1<<32 - 1, Backup: 65535 - uint16(code), Ready: true, Code: code, Stamp: 1<<64 - 1}
		if code == 32768 {
			h.Backup = uint16(code)
		}
		fmt.Printf("oracle: %d %d %d %t %t %t\n",
			h.Code, h.Backup, Project(h), Listed(h), Different(h), Same(h.Code, Reading(h.Backup)))
	}
}
