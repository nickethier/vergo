// Copyright 2020 The Go Authors. All rights reserved.
// Go's license is at https://go.dev/LICENSE.

// This file is made from net/netip/netip.go in Go's own library. Do not edit it.
// source_test.go makes it, and says why each change keeps what the code does.

// Package parse is netip.ParseAddr in a form that Vergo can read. It does
// the same, and panics in the same cases. The differences are:
//
//   - Bytes are in slices of 4 and 16 bytes, not in arrays, and parseIPv4Fields
//     returns its four bytes. In Go's source, it writes them for its caller.
//   - parseIPv6 is in three functions, and has a loop for clear.
//   - encoding/binary and strings stand for two internal packages.
//   - unique.Make is not here. A handle holds the details of the address itself.
//     So a proof about this package says nothing about unique.Make.
package parse

import (
	"encoding/binary"
	"math"
	"strconv"
	"strings"
)

// handle stands for unique.Handle[addrDetail]. Two handles from unique.Make are
// equal exactly if their details are, and none is equal to the zero handle. The
// same is true here.
type handle struct {
	made   bool
	detail addrDetail
}

type uint128 struct {
	hi uint64
	lo uint64
}

type Addr struct {
	// addr is the hi and lo bits of an IPv6 address. If z==z4,
	// hi and lo contain the IPv4-mapped IPv6 address.
	//
	// hi and lo are constructed by interpreting a 16-byte IPv6
	// address as a big-endian 128-bit number. The most significant
	// bits of that number go into hi, the rest into lo.
	//
	// For example, 0011:2233:4455:6677:8899:aabb:ccdd:eeff is stored as:
	//  addr.hi = 0x0011223344556677
	//  addr.lo = 0x8899aabbccddeeff
	//
	// We store IPs like this, rather than as [16]byte, because it
	// turns most operations on IPs into arithmetic and bit-twiddling
	// operations on 64-bit registers, which is much faster than
	// bytewise processing.
	addr uint128

	// Details about the address, wrapped up together and canonicalized.
	z handle
}

type addrDetail struct {
	isV6   bool   // IPv4 is false, IPv6 is true.
	zoneV6 string // != "" only if IsV6 is true.
}

var (
	z0    handle
	z4    = handle{made: true}
	z6noz = handle{made: true, detail: addrDetail{isV6: true}}
)

func IPv6Unspecified() Addr { return Addr{z: z6noz} }

func AddrFrom4(addr []byte) Addr {
	return Addr{
		addr: uint128{0, 0xffff00000000 | uint64(addr[0])<<24 | uint64(addr[1])<<16 | uint64(addr[2])<<8 | uint64(addr[3])},
		z:    z4,
	}
}

func AddrFrom16(addr []byte) Addr {
	return Addr{
		addr: uint128{
			binary.BigEndian.Uint64(addr[:8]),
			binary.BigEndian.Uint64(addr[8:]),
		},
		z: z6noz,
	}
}

func ParseAddr(s string) (Addr, error) {
	for i := 0; i < len(s); i++ {
		switch s[i] {
		case '.':
			return parseIPv4(s)
		case ':':
			return parseIPv6(s)
		case '%':
			// Assume that this was trying to be an IPv6 address with
			// a zone specifier, but the address is missing.
			return Addr{}, parseAddrError{in: s, msg: "missing IPv6 address"}
		}
	}
	return Addr{}, parseAddrError{in: s, msg: "unable to parse IP"}
}

type parseAddrError struct {
	in  string // the string given to ParseAddr
	msg string // an explanation of the parse failure
	at  string // optionally, the unparsed portion of in at which the error occurred.
}

func (err parseAddrError) Error() string {
	q := strconv.Quote
	if err.at != "" {
		return "ParseAddr(" + q(err.in) + "): " + err.msg + " (at " + q(err.at) + ")"
	}
	return "ParseAddr(" + q(err.in) + "): " + err.msg
}

func parseIPv4Fields(in string, off, end int) ([]uint8, error) {
	fields := make([]uint8, 4)
	var val, pos int
	var digLen int // number of digits in current octet
	s := in[off:end]
	for i := 0; i < len(s); i++ {
		if s[i] >= '0' && s[i] <= '9' {
			if digLen == 1 && val == 0 {
				return nil, parseAddrError{in: in, msg: "IPv4 field has octet with leading zero"}
			}
			val = val*10 + int(s[i]) - '0'
			digLen++
			if val > 255 {
				return nil, parseAddrError{in: in, msg: "IPv4 field has value >255"}
			}
		} else if s[i] == '.' {
			// .1.2.3
			// 1.2.3.
			// 1..2.3
			if i == 0 || i == len(s)-1 || s[i-1] == '.' {
				return nil, parseAddrError{in: in, msg: "IPv4 field must have at least one digit", at: s[i:]}
			}
			// 1.2.3.4.5
			if pos == 3 {
				return nil, parseAddrError{in: in, msg: "IPv4 address too long"}
			}
			fields[pos] = uint8(val)
			pos++
			val = 0
			digLen = 0
		} else {
			return nil, parseAddrError{in: in, msg: "unexpected character", at: s[i:]}
		}
	}
	if pos < 3 {
		return nil, parseAddrError{in: in, msg: "IPv4 address too short"}
	}
	fields[3] = uint8(val)
	return fields, nil
}

func parseIPv4(s string) (ip Addr, err error) {
	fields, err := parseIPv4Fields(s, 0, len(s))
	if err != nil {
		return Addr{}, err
	}
	return AddrFrom4(fields), nil
}

func parseIPv6(in string) (Addr, error) {
	s := in

	// Split off the zone right from the start. Yes it's a second scan
	// of the string, but trying to handle it inline makes a bunch of
	// other inner loop conditionals more expensive, and it ends up
	// being slower.
	zone := ""
	i := strings.IndexByte(s, '%')
	if i != -1 {
		s, zone = s[:i], s[i+1:]
		if zone == "" {
			// Not allowed to have an empty zone if explicitly specified.
			return Addr{}, parseAddrError{in: in, msg: "zone must be a non-empty string"}
		}
	}

	ip := make([]byte, 16)
	ellipsis := -1 // position of ellipsis in ip

	// Might have leading ellipsis
	if len(s) >= 2 && s[0] == ':' && s[1] == ':' {
		ellipsis = 0
		s = s[2:]
		// Might be only ellipsis
		if len(s) == 0 {
			return IPv6Unspecified().WithZone(zone), nil
		}
	}

	// Loop, parsing hex numbers followed by colon.
	i = 0
	for i < 16 {
		// Hex number. Similar to parseIPv4, inlining the hex number
		// parsing yields a significant performance increase.
		off, acc, err := parseGroup(in, s)
		if err != nil {
			return Addr{}, err
		}

		// If followed by dot, might be in trailing IPv4.
		if off < len(s) && s[off] == '.' {
			if ellipsis < 0 && i != 12 {
				// Not the right place.
				return Addr{}, parseAddrError{in: in, msg: "embedded IPv4 address must replace the final 2 fields of the address", at: s}
			}
			if i+4 > 16 {
				// Not enough room.
				return Addr{}, parseAddrError{in: in, msg: "too many hex fields to fit an embedded IPv4 at the end of the address", at: s}
			}

			end := len(in)
			if len(zone) > 0 {
				end -= len(zone) + 1
			}
			_, _ = ip[i], ip[i+3]
			fields, err := parseIPv4Fields(in, end-len(s), end)
			if err != nil {
				return Addr{}, err
			}
			for j := range 4 {
				ip[i+j] = fields[j]
			}
			s = ""
			i += 4
			break
		}

		// Save this 16-bit chunk.
		ip[i] = byte(acc >> 8)
		ip[i+1] = byte(acc)
		i += 2

		// Stop at end of string.
		s = s[off:]
		if len(s) == 0 {
			break
		}

		// Otherwise must be followed by colon and more.
		if s[0] != ':' {
			return Addr{}, parseAddrError{in: in, msg: "unexpected character, want colon", at: s}
		} else if len(s) == 1 {
			return Addr{}, parseAddrError{in: in, msg: "colon must be followed by more characters", at: s}
		}
		s = s[1:]

		// Look for ellipsis.
		if s[0] == ':' {
			if ellipsis >= 0 { // already have one
				return Addr{}, parseAddrError{in: in, msg: "multiple :: in address", at: s}
			}
			ellipsis = i
			s = s[1:]
			if len(s) == 0 { // can be at end
				break
			}
		}
	}

	return finishIPv6(in, s, zone, ip, i, ellipsis)
}

func parseGroup(in, s string) (int, uint32, error) {
	off := 0
	acc := uint32(0)
	for ; off < len(s); off++ {
		c := s[off]
		if c >= '0' && c <= '9' {
			acc = (acc << 4) + uint32(c-'0')
		} else if c >= 'a' && c <= 'f' {
			acc = (acc << 4) + uint32(c-'a'+10)
		} else if c >= 'A' && c <= 'F' {
			acc = (acc << 4) + uint32(c-'A'+10)
		} else {
			break
		}
		if off > 3 {
			//more than 4 digits in group, fail.
			return 0, 0, parseAddrError{in: in, msg: "each group must have 4 or less digits", at: s}
		}
		if acc > math.MaxUint16 {
			// Overflow, fail.
			return 0, 0, parseAddrError{in: in, msg: "IPv6 field has value >=2^16", at: s}
		}
	}
	if off == 0 {
		// No digits found, fail.
		return 0, 0, parseAddrError{in: in, msg: "each colon-separated field must have at least one digit", at: s}
	}

	return off, acc, nil
}

func finishIPv6(in, s, zone string, given []byte, i, ellipsis int) (Addr, error) {
	ip := append([]byte(nil), given...)

	// Must have used entire string.
	if len(s) != 0 {
		return Addr{}, parseAddrError{in: in, msg: "trailing garbage after address", at: s}
	}

	// If didn't parse enough, expand ellipsis.
	if i < 16 {
		if ellipsis < 0 {
			return Addr{}, parseAddrError{in: in, msg: "address string too short"}
		}
		n := 16 - i
		for j := i - 1; j >= ellipsis; j-- {
			ip[j+n] = ip[j]
		}
		for j := ellipsis; j < ellipsis+n; j++ {
			ip[j] = 0
		}
	} else if ellipsis >= 0 {
		// Ellipsis must represent at least one 0 group.
		return Addr{}, parseAddrError{in: in, msg: "the :: must expand to at least one field of zeros"}
	}
	return AddrFrom16(ip).WithZone(zone), nil
}

func (ip Addr) Is4() bool {
	return ip.z == z4
}

func (ip Addr) Is6() bool {
	return ip.z != z0 && ip.z != z4
}

func (ip Addr) WithZone(zone string) Addr {
	if !ip.Is6() {
		return ip
	}
	if zone == "" {
		ip.z = z6noz
		return ip
	}
	ip.z = handle{made: true, detail: addrDetail{isV6: true, zoneV6: zone}}
	return ip
}
