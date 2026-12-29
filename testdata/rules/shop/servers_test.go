package shop

import "strings"

func RuleServerPortInRange(fallback int) bool {
	p := ServerPort(fallback)
	return p == fallback || 1024 <= p && p <= 65535
}

func RuleServerPortSame(fallback int) bool { return ServerPort(fallback) == ServerPort(fallback) }

func RuleServerNameOwnRegion(host, region string) bool {
	return region == "" || strings.HasSuffix(ServerName(host, region), "."+region)
}

func RuleServerNameHasRegion(host string) bool {
	return len(ServerName(host, "")) > len(host)
}
