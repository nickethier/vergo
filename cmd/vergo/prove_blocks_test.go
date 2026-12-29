package main

import "testing"

const blockSource = `package ids

import "errors"

type ID [5]byte

const letters = "0123456789ABCDEFGHJKMNPQRSTVWXYZ"

var errSize = errors.New("size")

func (id ID) write(to []byte) error {
	if len(to) != 12 {
		return errSize
	}
	to[0] = 'i'
	to[1] = 'd'
	to[2] = '-'
	to[3] = letters[id[0]>>3]
	to[4] = letters[(id[0]&7)<<2|id[1]>>6]
	to[5] = letters[(id[1]&62)>>1]
	to[6] = letters[(id[1]&1)<<4|id[2]>>4]
	to[7] = letters[(id[2]&15)<<1|id[3]>>7]
	to[8] = letters[(id[3]&124)>>2]
	to[9] = letters[(id[3]&3)<<3|id[4]>>5]
	to[10] = letters[id[4]&31]
	to[11] = letters[(id[0]^id[1]^id[2]^id[3]^id[4])&31]
	return nil
}

func (id ID) String() string {
	to := make([]byte, 12)
	_ = id.write(to)
	return string(to)
}

// Sum can panic: 63 is no index of letters.
func (id ID) Sum() string {
	to := make([]byte, 12)
	_ = id.write(to)
	to[0] = letters[id[0]&31]
	to[1] = letters[id[1]&31]
	to[2] = letters[id[2]&31]
	to[3] = letters[id[3]&31]
	to[4] = letters[id[4]&31]
	to[5] = letters[id[0]>>3]
	to[6] = letters[id[1]>>3]
	to[7] = letters[id[2]>>3]
	to[8] = letters[id[3]>>3]
	to[9] = letters[id[4]>>3]
	to[0] = letters[(id[0]^id[1])&31]
	to[1] = letters[(id[1]^id[2])&31]
	to[2] = letters[(id[2]^id[3])&31]
	to[3] = letters[(id[3]^id[4])&63]
	return string(to)
}
`

const blockTests = `package ids

import "strings"

func RuleLength(id ID) bool            { return len(id.String()) == 12 }
func RulePrefix(id ID) bool            { return strings.HasPrefix(id.String(), "id-") }
func RuleOneLine(id ID) bool           { return !strings.Contains(id.String(), "\n") }
func RulePathNoLimit(dir string, id ID) bool  { return len(dir+"/"+id.String()) == len(dir)+13 }
func RuleFalseLetter(id ID) bool       { return !strings.Contains(id.String(), "Z") }
func RuleFalseSum(id ID) bool          { return len(id.Sum()) == 12 }
`

// A function that writes a text letter by letter has many checks in a row.
func TestLongBlockRules(t *testing.T) {
	proveRules(t, blockSource, blockTests, 6)
}
