// Package addresses reads and writes web addresses with net/url.
package addresses

import (
	"net/url"
	"strconv"
)

// Host returns the host of an address, or nothing if it is no address.
func Host(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return ""
	}
	return u.Host
}

// Scheme returns the scheme in lower case.
func Scheme(raw string) (string, error) {
	u, err := url.Parse(raw)
	if err != nil {
		return "", err
	}
	return u.Scheme, nil
}

// SignedIn reports whether an address names a user.
func SignedIn(raw string) bool {
	u, err := url.Parse(raw)
	return err == nil && u.User != nil
}

func Query(s string) string { return "?q=" + url.QueryEscape(s) }

func Segment(s string) string { return "/" + url.PathEscape(s) }

// Term undoes the escapes in a query.
func Term(s string) (string, bool) {
	t, err := url.QueryUnescape(s)
	return t, err == nil
}

// Quoted calls strconv.Quote, which the messages of url's errors use.
func Quoted(s string) string { return strconv.Quote(s) }
