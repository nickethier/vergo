package core

import "golang.org/x/tools/go/ssa"

// blockState belongs to one walk of a block or its resumed tail. Recursive
// continuations get their own state, seeded with the effects up to the split.
type blockState struct {
	l      *lowering
	block  *ssa.BasicBlock
	env    bindings
	checks []*Expr
	stores []ReceiverStore
}

func (s *blockState) addCheck(inst ssa.Instruction, e *Expr) {
	s.l.p.locations.checks[e] = s.l.site(inst)
	s.checks = append(s.checks, e)
}

// Keep checks in SSA order even when an arithmetic result is discarded.
func (s *blockState) recordArithmetic(inst ssa.Instruction, e *Expr) {
	kind := operationCheck(e)
	if e.Type == "int" || kind == checkShift {
		s.l.renderSite(e, inst.Pos())
	}
	if kind != noCheck {
		if s.l.beforeCheck != nil {
			s.l.beforeCheck[e] = s.l.projectRoots(s.env)
		}
		s.addCheck(inst, e)
	}
}

// A node finishes the block and an error stops lowering. Otherwise handled
// consumes this instruction, and false leaves it for the next handler.
func (s *blockState) prepare(j int) (*Node, bool, error) {
	l, b, env := s.l, s.block, s.env
	inst := b.Instrs[j]
	if l.innerMaps {
		l.loseInner(env, inst)
	}
	if err := l.checkNilUse(env, inst); err != nil {
		return nil, false, err
	}
	if l.initializers[inst] {
		return nil, true, l.storeSame(env, inst, &s.stores)
	}
	if l.unknown != nil {
		if n, handled, err := l.unknownCall(b, j, env, &s.checks, s.stores); n != nil || handled || err != nil {
			return n, handled, err
		}
	}
	if v, ok := inst.(ssa.Value); ok && l.ignored[v] {
		return nil, true, nil
	}
	if v, ok := inst.(*ssa.Store); ok && l.ignored[v.Addr] {
		return nil, true, nil // Only an ignored function reads this variable.
	}
	if l.heldMaps {
		if n, handled, err := l.heldMapStep(b, j, env, s.checks, &s.stores); n != nil || handled || err != nil {
			return n, handled, err
		}
	}
	if l.nils != nil {
		if n, handled, err := l.nilStep(b, j, env, s.checks, s.stores); n != nil || handled || err != nil {
			return n, handled, err
		}
	}
	if n, handled, err := l.errorStep(b, j, env, &s.checks, s.stores); n != nil || handled || err != nil {
		return n, handled, err
	}
	if skip, err := l.errorPart(env, inst); skip || err != nil {
		return nil, skip, err
	}
	if l.pointers {
		if n, handled, err := l.pointerStep(b, j, env, s.checks, s.stores); n != nil || handled || err != nil {
			return n, handled, err
		}
	}
	if skip, err := l.errorfPart(env, inst); skip || err != nil {
		return nil, skip, err
	}
	if done, err := l.formattedText(env, inst); done || err != nil {
		return nil, done, err
	}
	return nil, l.computedStep(inst), nil
}

func (s *blockState) slices(inst ssa.Instruction) (*Node, bool, error) {
	l, env := s.l, s.env
	more, handled, err := l.byteArrayStep(env, inst)
	if err != nil {
		return nil, false, err
	}
	s.checks = append(s.checks, more...)
	if handled {
		return nil, true, nil
	}
	// This comes before buildSlice, which would take the make on its own.
	if check, handled := l.copiesString(env, inst); handled {
		if check != nil {
			s.addCheck(inst, check)
		}
		return nil, true, nil
	}
	if e, handled, err := l.buildSlice(env, inst); err != nil {
		return nil, false, err
	} else if handled {
		if e != nil {
			env[inst.(ssa.Value)] = e
			if requiresCheck(e) {
				s.addCheck(inst, e)
			}
		}
		return nil, true, nil
	}

	return nil, false, nil
}

func (s *blockState) storage(j int) (*Node, bool, error) {
	l, b, env := s.l, s.block, s.env
	inst := b.Instrs[j]
	if l.store != nil {
		n, handled, err := l.memoryAccess(env, inst, &s.stores)
		if n != nil {
			n.Checks, n.ReceiverStores = s.checks, s.stores
		}
		if n != nil || handled || err != nil {
			return n, handled, err
		}
	}
	if v, ok := inst.(ssa.Value); ok {
		if e := l.folded(v); e != nil {
			env[v] = e
			return nil, true, nil
		}
	}
	if c, ok := inst.(*ssa.Call); ok {
		if e := l.digestCall(env, c); e != nil {
			env[c] = e
			return nil, true, nil
		}
		e := l.searchCall(env, c)
		if e == nil {
			e = l.zoneCall(env, c)
		}
		if e != nil {
			env[c] = e
			return nil, true, nil
		}
		if e := l.numberOfBool(env, c); e != nil {
			env[c] = e
			return nil, true, nil
		}
	}
	if handled, err := l.listMap(env, inst); handled || err != nil {
		return nil, handled, err
	}
	if writesMap(inst) != "" {
		n, err := l.localMap(b, j, env, s.checks, s.stores)
		return n, true, err
	}
	if handled, check, err := l.variableRead(env, inst); err != nil {
		return nil, false, err
	} else if handled {
		if check != nil {
			s.addCheck(inst, check)
		}
		return nil, true, nil
	}
	if handled, err := l.captureStorage(env, inst); handled || err != nil {
		return nil, handled, err
	}
	if handled, err := l.scalarStorage(env, inst); handled || err != nil {
		return nil, handled, err
	}
	if access, handled, err := l.indexedAccess(env, inst, &s.stores); err != nil {
		return nil, false, err
	} else if handled {
		for _, check := range access {
			s.addCheck(inst, check)
		}
		return nil, true, nil
	}
	if l.variants != nil {
		return l.variantStep(b, j, env, s.checks, s.stores)
	}

	return nil, false, nil
}
