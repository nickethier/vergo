package library

import (
	"os"
	"strconv"
)

// Region prefers the argument, then the environment.
func Region(given, fallback string) string {
	if given != "" {
		return given
	}
	if v, ok := os.LookupEnv("VERGO_REGION"); ok {
		return v
	}
	return fallback
}

// Port accepts only ports that a server can use.
func Port() int {
	n, err := strconv.Atoi(os.Getenv("VERGO_PORT"))
	if err != nil || n < 1 || n > 65535 {
		return 8080
	}
	return n
}

// Missing counts the variables that are not set.
func Missing(names []string) int {
	n := 0
	for _, name := range names {
		if _, ok := os.LookupEnv(name); !ok {
			n++
		}
	}
	return n
}

// Steady reads a variable twice, and other code can change it in between.
func Steady() bool { return os.Getenv("VERGO_PORT") == os.Getenv("VERGO_PORT") }
