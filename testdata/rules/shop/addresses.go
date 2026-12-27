package shop

import (
	"net/url"
	"strings"
)

// CallbackHost returns the host that a customer is sent back to. It refuses an
// address without a host and one that is not encrypted.
func CallbackHost(raw string) (string, bool) {
	u, err := url.Parse(raw)
	if err != nil || u.Scheme != "https" || u.Host == "" {
		return "", false
	}
	return u.Host, true
}

// AfterLogin returns where to send a customer who logged in: to the address that
// they asked for if it is in this shop, and else to the front page.
func AfterLogin(raw string) string {
	u, err := url.Parse(raw)
	if err != nil || u.Scheme != "https" || u.Host != "shop.example" {
		return "/"
	}
	return raw
}

// SearchLink is the address of a search for a text.
func SearchLink(text string) string { return "/search?q=" + url.QueryEscape(text) }

// TagLink is the address of the page for a tag.
func TagLink(tag string) string { return "/tags/" + url.PathEscape(tag) }

// SearchTerm reads the text of a search back. It refuses a text that is too long.
func SearchTerm(query string) (string, bool) {
	term, err := url.QueryUnescape(strings.TrimPrefix(query, "q="))
	if err != nil || len(term) > 100 {
		return "", false
	}
	return term, true
}
