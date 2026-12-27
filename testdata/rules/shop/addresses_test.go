package shop

import (
	"net/url"
	"strings"
)

func RuleCallbackHostIsThere(raw string) bool {
	host, ok := CallbackHost(raw)
	return ok == (host != "")
}

func RuleCallbackHostReads(n int) bool {
	host, ok := CallbackHost("https://pay.example/done?order=7")
	return ok && host == "pay.example"
}

func RuleCallbackHostNoSlash(raw string) bool {
	host, _ := CallbackHost(raw)
	return !strings.Contains(host, "/")
}

func RuleAfterLoginKnown(raw string) bool {
	to := AfterLogin(raw)
	return to == "/" || to == raw
}

func RuleAfterLoginLeavesOthers(n int) bool { return AfterLogin("https://shop.example.evil/") == "/" }

func RuleSearchLinkOneTerm(text string) bool { return !strings.Contains(url.QueryEscape(text), "&") }

func RuleTagLinkOnePart(tag string) bool { return !strings.Contains(url.PathEscape(tag), "/") }

func RuleSearchTermShort(query string) bool {
	term, ok := SearchTerm(query)
	return len(term) <= 100 && (ok || term == "")
}

// False: PathEscape keeps the characters & and =.
func RuleTagLinkNoAmpersand(tag string) bool { return !strings.Contains(TagLink(tag), "&") }
