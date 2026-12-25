package cache

type Stats struct {
	Hits   uint64
	log    [][]string
	Misses uint32
}

// Cache mixes modeled fields with a mutex-like channel, a self reference, a
// callback and a map. Methods may use only the modeled ones.
type Cache struct {
	lock    chan struct{}
	Used    uint64
	next    *Cache
	Limit   uint64
	onEvict func(uint64)
	Stats   Stats
	watch   *uint64
	entries map[string]uint64
}

func (c *Cache) Remaining() uint64 {
	if c.Used >= c.Limit {
		return 0
	}
	return c.Limit - c.Used
}

func (c *Cache) Full() bool { return c.Remaining() == 0 }

func (c *Cache) Take(n uint64) bool {
	if n > c.Limit || c.Used > c.Limit-n {
		c.Stats.Misses++
		return false
	}
	c.Used += n
	c.Stats.Hits++
	return true
}

func (c *Cache) Reset() { c.Used = 0 }

type Version struct {
	Major, Minor uint64
	pre          [1]string
	original     *string
}

func (v Version) Newer(w Version) bool {
	return v.Major > w.Major || v.Major == w.Major && v.minor() > w.minor()
}

func (v Version) minor() uint64 { return v.Minor }

// Every method below uses a field without a model, directly or as part of a
// whole struct.

func (c *Cache) Last() bool           { return c.next == nil }
func (c *Cache) Logged() int          { return len(c.Stats.log) }
func (c *Cache) Nested() bool         { return c.Last() }
func (c *Cache) Unlink()              { c.Used = 0; c.next = nil }
func (c *Cache) Watch() bool          { return *c.watch == 0 }
func (c *Cache) Evict()               { c.Used--; c.onEvict(c.Used) }
func (c *Cache) Unlock()              { c.Used = 0; <-c.lock }
func (c *Cache) Clear()               { *c = Cache{Limit: c.Limit} }
func (c *Cache) ClearStats()          { c.Stats = Stats{} }
func (c *Cache) Snapshot() Stats      { c.Used++; return c.Stats }
func (c *Cache) Addr() bool           { p := &c.watch; return p != nil }
func (v Version) Pre() bool           { return v.pre[0] == "" }
func (v Version) Bump() Version       { v.Minor++; return v }
func (v Version) Same(w Version) bool { return v == w }
func (v Version) Boxed() bool         { return any(v) == any(v) }
func (v Version) Indirect() bool      { return prerelease(v) }
func prerelease(v Version) bool       { return v.pre[0] != "" }

type release Version

func (v Version) Converted() uint64 { return release(v).Major }
func Free(v Version) uint64         { return v.Major }
