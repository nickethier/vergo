package common

import "testing"

// Compare the entire record after every update, including both root fields.
func TestVergoMetaBaseline(t *testing.T) {
	base := Meta{magic: 1, version: 2, pageSize: 4096, flags: 3, root: InBucket{root: 7, sequence: 11}, freelist: 13, pgid: 17, txid: 19, checksum: 23}
	for _, v := range []uint64{0, 1, 3, 1 << 32, 1 << 63, ^uint64(0) - 1, ^uint64(0)} {
		m, want := base, base
		check := func(method string, ok bool) {
			t.Helper()
			if !ok || m != want {
				t.Fatalf("%s at %#x: got %+v want %+v", method, v, m, want)
			}
		}
		m.SetFreelist(Pgid(v))
		want.freelist = Pgid(v)
		check("SetFreelist", m.Freelist() == Pgid(v))
		check("IsFreelistPersisted", m.IsFreelistPersisted() == (v != 0xffffffffffffffff))
		m.SetTxid(Txid(v))
		want.txid = Txid(v)
		check("SetTxid", m.Txid() == Txid(v))
		m.IncTxid()
		want.txid = Txid(v + 1)
		check("IncTxid", m.Txid() == Txid(v+1))
		m.DecTxid()
		want.txid = Txid(v)
		check("DecTxid after IncTxid", m.Txid() == Txid(v))
		m.DecTxid()
		want.txid = Txid(v - 1)
		check("DecTxid", m.Txid() == Txid(v-1))
		m.IncTxid()
		want.txid = Txid(v)
		check("IncTxid after DecTxid", m.Txid() == Txid(v))
		root := InBucket{root: Pgid(v), sequence: ^v}
		m.SetRootBucket(root)
		want.root = root
		root.sequence++
		check("SetRootBucket", m.IsFreelistPersisted() == (v != 0xffffffffffffffff))
		m.SetPgid(Pgid(^v))
		want.pgid = Pgid(^v)
		check("SetPgid", m.Pgid() == Pgid(^v))
		m.SetChecksum(v)
		want.checksum = v
		check("SetChecksum", m.Checksum() == v)
		u := uint32(v)
		m.SetMagic(u)
		want.magic = u
		check("SetMagic", m.Magic() == u)
		m.SetVersion(^u)
		want.version = ^u
		check("SetVersion", m.Version() == ^u)
		m.SetPageSize(u + 1)
		want.pageSize = u + 1
		check("SetPageSize", m.PageSize() == u+1)
		m.SetFlags(u - 1)
		want.flags = u - 1
		check("SetFlags", m.Flags() == u-1)
	}
}
