package pageoracle

type Bucket struct{ Page, Sequence uint64 }
type Metadata struct {
	Root    Bucket
	ID      uint64
	Reserve Bucket
}

type Reordered struct {
	ID      uint64
	Reserve Bucket
	Root    Bucket
}

func (m *Metadata) Advance()          { m.ID++ }
func (m *Metadata) Replace(b Bucket)  { m.Root = b }
func (m *Reordered) Advance()         { m.ID++ }
func (m *Reordered) Replace(b Bucket) { m.Root = b }
