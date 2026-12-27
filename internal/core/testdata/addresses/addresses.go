// Package addresses has functions about web addresses for the comparison with Go.
package addresses

import "net/url"

func Host(raw string) string {
	u, err := url.Parse(raw)
	if err != nil {
		return "!"
	}
	return u.Host
}

func Parts(raw string) (scheme, opaque, path, rawPath, query, fragment string) {
	u, err := url.Parse(raw)
	if err != nil {
		return "!", "", "", "", "", ""
	}
	return u.Scheme, u.Opaque, u.Path, u.RawPath, u.RawQuery, u.Fragment + "|" + u.RawFragment
}

func Flags(raw string) (force, omit, user bool) {
	u, err := url.Parse(raw)
	if err != nil {
		return false, false, false
	}
	return u.ForceQuery, u.OmitHost, u.User != nil
}

func QueryEscape(s string) string { return url.QueryEscape(s) }
func PathEscape(s string) string  { return url.PathEscape(s) }

func QueryUnescape(s string) (string, bool) {
	t, err := url.QueryUnescape(s)
	return t, err == nil
}

func PathUnescape(s string) (string, bool) {
	t, err := url.PathUnescape(s)
	return t, err == nil
}
