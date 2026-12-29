package shop

import (
	"errors"
	"strings"
)

// Records of the shop have keys such as "order/2041" in a store.

var errBadKey = errors.New("bad key")

func RecordKey(kind, id string) string { return kind + "/" + id }

// ParseRecordKey reads a key back.
func ParseRecordKey(key string) (kind, id string, err error) {
	kind, id, ok := strings.Cut(key, "/")
	if !ok || kind == "" || id == "" {
		return "", "", errBadKey
	}
	return kind, id, nil
}

// StorePlace is a place in the warehouse, written as "hall/aisle/number".
type StorePlace struct{ Hall, Aisle, Number string }

func (r StorePlace) String() string { return r.Hall + "/" + r.Aisle + "/" + r.Number }

func ParseStorePlace(s string) (StorePlace, bool) {
	i := strings.IndexByte(s, '/')
	if i <= 0 {
		return StorePlace{}, false
	}
	hall, rest := s[:i], s[i+1:]
	j := strings.IndexByte(rest, '/')
	if j <= 0 || j == len(rest)-1 {
		return StorePlace{}, false
	}
	return StorePlace{hall, rest[:j], rest[j+1:]}, true
}

// TillAddress reads the address of a till, which can leave out the port.
func TillAddress(address string) (host, port string) {
	host, port, ok := strings.Cut(address, ":")
	if !ok {
		return address, "80"
	}
	return host, port
}

// StaffID returns the number in "staff:12".
func StaffID(key string) (id string, ok bool) {
	id, ok = strings.CutPrefix(key, "staff:")
	return id, ok && id != ""
}
