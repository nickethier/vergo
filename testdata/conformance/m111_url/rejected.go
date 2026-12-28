package addresses

import (
	"net/url"
)

// Text needs URL.String, whose builder is passed to a method of Userinfo.
func Text(u *url.URL) string { return u.String() }

// Values needs a map of slices that ParseQuery fills and an error that it keeps.
func Values(raw string) (string, error) {
	v, err := url.ParseQuery(raw)
	return v.Get("q"), err
}
