package main

import (
	"fmt"
	"strings"
)

// Explicit migration only. Ordinary Go is never matched by line patterns.
func migrate(data []byte) {
	lines := strings.Split(string(data), "\n")
	inside := false
	for i, line := range lines {
		s := strings.TrimSpace(line)
		if inside {
			if s == "} {" {
				lines[i] = "    }"
				inside = false
				continue
			}
			if !strings.HasPrefix(s, "requires ") && !strings.HasPrefix(s, "ensures ") {
				stop("unsupported legacy clause at line", i+1)
			}
			lines[i] = "        " + s
		} else if strings.HasPrefix(s, "func ") && strings.HasSuffix(s, " contract {") {
			lines[i] = strings.TrimSuffix(s, " contract {") + " {\n    @contract {"
			inside = true
		}
	}
	if inside {
		stop("unterminated legacy contract")
	}
	fmt.Print(strings.Join(lines, "\n"))
}
