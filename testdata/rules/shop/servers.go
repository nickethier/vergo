package shop

import (
	"os"
	"strconv"
)

// ServerPort reads the port from the environment. The fallback is for a variable
// that is missing or that has no usable port.
func ServerPort(fallback int) int {
	n, err := strconv.Atoi(os.Getenv("SHOP_PORT"))
	if err != nil || n < 1024 || n > 65535 {
		return fallback
	}
	return n
}

// ServerName joins a host and a region. The region of the caller comes first,
// then the one from the environment.
func ServerName(host, region string) string {
	r, ok := os.LookupEnv("SHOP_REGION")
	if !ok || r == "" {
		r = "eu"
	}
	if region != "" {
		r = region
	}
	return host + "." + r
}
