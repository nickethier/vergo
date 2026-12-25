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
	recordSnapshots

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
	44: recordSnapshots,
	54: recordSnapshots | branchStores,
	80: explicitFuel | branchStores,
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
	if c.has(recordSnapshots) && len(p.Slots) != 0 {
		c |= explicitFuel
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
func (p *Program) hasMemory() bool {
	return p.capabilities()&(pairSnapshots|tripleSnapshots|recordSnapshots) != 0
}

// MemoryWidth returns the number of snapshot roots in the value boundary.
// The general layout is self-delimiting: identity arguments are followed by
// non-scalar records, so scalar uintptr arguments cannot change this count.
func (p *Program) MemoryWidth() int {
	switch {
	case p.HasMemoryPair():
		return 2
	case p.HasMemoryTriple():
		return 3
	case p.capabilities().has(recordSnapshots):
		i := 0
		for i < len(p.Inputs) && p.Inputs[i] == "uintptr" {
			i++
		}
		return i
	}
	return 0
}

func (p *Program) HasMaps() bool       { return p.capabilities().has(mapSnapshots) }
func (p *Program) HasStorage() bool    { return p.capabilities().has(backingStorage) }
func (p *Program) HasUnwind() bool     { return p.capabilities().has(unwindOutcome) }
func (p *Program) genericLoop() bool   { return p.capabilities().has(explicitFuel) }
func (p *Program) programStores() bool { return p.capabilities().has(valueIR | receiverWriter) }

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
	if (p.InlinedStorage != "" || p.StorageTypeArity != nil) && !c.has(backingStorage) {
		return fmt.Errorf("storage helper requires storage IR")
	}
	if p.FailureState && !p.hasMemory() {
		return fmt.Errorf("failure snapshots require memory roots")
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
	case explicitFuel | loopControl, explicitFuel | loopControl | receiverReader, explicitFuel | loopControl | receiverWriter:
		// The caller checks the shared edge and its continuation.
		return nil
	case explicitFuel | loopControl | sliceWriter,
		explicitFuel | loopControl | pairSnapshots, explicitFuel | loopControl | pairSnapshots | mapSnapshots,
		pairSnapshots, pairSnapshots | mapSnapshots, tripleSnapshots, recordSnapshots, recordSnapshots | explicitFuel | loopControl, recordSnapshots | branchStores:
		if !root {
			return fmt.Errorf("typed loops and memory roots require a root function")
		}
		return nil
	case branchStores, explicitFuel | branchStores | loopControl: // Validate replays the calls on local structs.
		return nil
	case valueIR | receiverWriter, branchStores | receiverWriter:
		// Validate restricts the caller of a writing method.
		return nil
	case backingStorage, backingStorage | loopControl, unwindOutcome:
		if !root || len(p.Callees) != 0 {
			return fmt.Errorf("selected capabilities require a standalone root")
		}
		return nil
	default:
		return fmt.Errorf("unsupported combination of control and memory effects")
	}
}
