package core

import "fmt"

// capabilities describe a single unit. Some distinctions (notably a
// specialized unwind outcome vs an ordinary four-tuple) are erased from
// the body and must be recovered from the wire format. Others, such as
// control flow and exclusive writes, are explicit in the structured IR.
type capabilities uint16

const (
	valueIR capabilities = 1 << iota
	branchStores
	explicitFuel
	pairSnapshots
	mapSnapshots
	backingStorage
	unwindOutcome
	tripleSnapshots
	mapOrderWitness

	// Derived from the unit, never additional wire tags.
	loopControl
	sliceWriter
	receiverWriter
	receiverReader
)

// The only correspondence between historical serialization tags and
// semantics. Preserve these tags in JSON and proof receipts. Reserved gaps
// decode to zero, which is never an admissible capability set.
var wireFeatures = [...]capabilities{
	1:  valueIR,
	2:  branchStores,
	3:  explicitFuel,
	4:  pairSnapshots,
	5:  backingStorage,
	6:  pairSnapshots | mapSnapshots,
	10: unwindOutcome,
	30: explicitFuel | pairSnapshots,
	31: explicitFuel | pairSnapshots | mapSnapshots,
	36: tripleSnapshots,
	43: valueIR | mapOrderWitness,
}

// Lowering selects a supported combination. Unknown combinations produce
// an invalid program rather than falling back to the ordinary value ABI.
func wireVersion(features capabilities) int {
	for version, supported := range wireFeatures {
		if supported == features {
			return version
		}
	}
	return 0
}

func (p *Program) capabilities() capabilities {
	if p == nil || p.Version < 0 || p.Version >= len(wireFeatures) {
		return 0
	}
	c := wireFeatures[p.Version]
	if c == 0 {
		return 0
	}
	if p.Step != nil {
		c |= loopControl
	}
	if p.Writable {
		c |= sliceWriter
	}
	if p.WritableReceiver {
		c |= receiverWriter
	}
	if p.ReadOnlyReceiver {
		c |= receiverReader
	}
	return c
}

func (c capabilities) has(feature capabilities) bool { return c&feature == feature }

// These queries describe the selected ABI during lowering as well as
// after validation. Only Validate establishes that a body implements it.
func (p *Program) HasMemoryTriple() bool { return p.capabilities().has(tripleSnapshots) }
func (p *Program) HasMemoryPair() bool   { return p.capabilities().has(pairSnapshots) }
func (p *Program) HasMaps() bool         { return p.capabilities().has(mapSnapshots) }
func (p *Program) HasStorage() bool      { return p.capabilities().has(backingStorage) }
func (p *Program) HasUnwind() bool       { return p.capabilities().has(unwindOutcome) }
func (p *Program) genericLoop() bool     { return p.capabilities().has(explicitFuel) }
func (p *Program) programStores() bool   { return p.capabilities().has(valueIR | receiverWriter) }

// Check combinations before inspecting operands. Layout-specific validation
// still checks the actual effects, state transitions and result shapes.
func (p *Program) checkCapabilities(root bool) error {
	c := p.capabilities()
	if c == 0 {
		return fmt.Errorf("missing function or unsupported version")
	}
	if p.MapOrder != c.has(mapOrderWitness) {
		return fmt.Errorf("inconsistent map order witness")
	}
	if p.InlinedStorage != "" && !c.has(backingStorage) {
		return fmt.Errorf("storage helper requires storage IR")
	}
	if p.FailureState && !p.HasMemoryPair() {
		return fmt.Errorf("failure snapshots require paired memory")
	}
	if p.Recursive && !c.has(sliceWriter|loopControl) {
		return fmt.Errorf("recursive call requires a writable slice transformer with a loop")
	}
	if p.programStores() != (len(p.ReceiverStores) > 0) {
		return fmt.Errorf("inconsistent writable receiver effect")
	}
	switch c {
	case valueIR | mapOrderWitness:
		if !root || !p.validMapOrder() {
			return fmt.Errorf("invalid map order witness")
		}
		return nil
	case valueIR, valueIR | loopControl, valueIR | sliceWriter, valueIR | loopControl | sliceWriter, valueIR | receiverReader:
		return nil
	case explicitFuel | loopControl, explicitFuel | loopControl | sliceWriter,
		explicitFuel | loopControl | pairSnapshots, explicitFuel | loopControl | pairSnapshots | mapSnapshots,
		pairSnapshots, pairSnapshots | mapSnapshots:
		if !root {
			return fmt.Errorf("typed loops and memory pairs require a root function")
		}
		return nil
	case tripleSnapshots, valueIR | receiverWriter, branchStores | receiverWriter, backingStorage, backingStorage | loopControl, unwindOutcome:
		if !root || len(p.Callees) != 0 {
			return fmt.Errorf("selected capabilities require a standalone root")
		}
		return nil
	default:
		return fmt.Errorf("unsupported combination of control and memory effects")
	}
}
