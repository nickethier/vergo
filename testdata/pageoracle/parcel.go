package pageoracle

type Marker uint16
type Ticket uint64

const (
	start  Marker = 1
	middle Marker = 2
	finish Marker = 4
	index  Marker = 16
)

type Parcel struct {
	Stamp  uint16
	Mark   Marker
	Span   uint32
	Ticket Ticket
}

// RotatedParcel moves each field to a different position in the record.
type RotatedParcel struct {
	Mark   Marker
	Ticket Ticket
	Stamp  uint16
	Span   uint32
}

func (p *Parcel) IsStart() bool  { return p.Mark == start }
func (p *Parcel) IsMiddle() bool { return p.Mark == middle }
func (p *Parcel) IsFinish() bool { return p.Mark == finish }
func (p *Parcel) IsIndex() bool  { return p.Mark == index }

func (p *Parcel) IsKnown() bool {
	return p.IsStart() || p.IsMiddle() || p.IsFinish() || p.IsIndex()
}

func (p *Parcel) Code() Marker     { return p.Mark }
func (p *Parcel) Sequence() uint16 { return p.Stamp }

func (p *RotatedParcel) IsStart() bool  { return p.Mark == start }
func (p *RotatedParcel) IsMiddle() bool { return p.Mark == middle }
func (p *RotatedParcel) IsFinish() bool { return p.Mark == finish }
func (p *RotatedParcel) IsIndex() bool  { return p.Mark == index }

func (p *RotatedParcel) IsKnown() bool {
	return p.IsStart() || p.IsMiddle() || p.IsFinish() || p.IsIndex()
}

func (p *RotatedParcel) Code() Marker     { return p.Mark }
func (p *RotatedParcel) Sequence() uint16 { return p.Stamp }

func (p *Parcel) Advance()                { p.Ticket++ }
func (p *RotatedParcel) Advance()         { p.Ticket++ }
func (p *Parcel) SetMark(v Marker)        { p.Mark = v }
func (p *RotatedParcel) SetMark(v Marker) { p.Mark = v }
