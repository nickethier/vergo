package core

import (
	"encoding/hex"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// A fixed table is a package array of bytes, Booleans or structs of them, such
// as the first-byte table of unicode/utf8. Only its declaration sets it, to
// constants, so a read is a lookup in constant data. Each column holds one
// struct field, or the whole element when the element is not a struct.
type fixedTable struct {
	elem    types.Type
	columns [][]byte
}

// maxTable is the number of entries that a byte can index.
const maxTable = 256

// cellType reports whether one column can hold values of type t.
func cellType(t types.Type) bool {
	basic, ok := t.Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Uint8 || basic.Kind() == types.Bool)
}

// fixedTable returns the table that v holds, or nil for any other variable.
func (g *graph) fixedTable(v *ssa.Global) *fixedTable {
	array, ok := derefType(v.Type()).Underlying().(*types.Array)
	if !ok || array.Len() < 1 || array.Len() > maxTable {
		return nil
	}
	fields := []types.Type{array.Elem()}
	st, record := array.Elem().Underlying().(*types.Struct)
	if record {
		fields = nil
		for field := range st.Fields() {
			fields = append(fields, field.Type())
		}
	}
	if len(fields) == 0 || slices.ContainsFunc(fields, func(t types.Type) bool { return !cellType(t) }) {
		return nil
	}
	if t, ok := g.errors.tables[v]; ok {
		return t
	}
	g.errors.tables[v] = nil
	value, _ := g.variable(v)
	if value == nil {
		return nil
	}
	t := &fixedTable{elem: array.Elem()}
	for column := range fields {
		cells := make([]byte, array.Len())
		for i := range cells {
			cell := value.part(i)
			if record {
				cell = cell.part(column)
			}
			switch {
			case cell.opaque:
				return nil
			case cell.value == nil:
			case cell.value.Kind() == constant.Bool:
				if constant.BoolVal(cell.value) {
					cells[i] = 1
				}
			default:
				n, _ := constant.Uint64Val(constant.ToInt(cell.value))
				cells[i] = byte(n)
			}
		}
		t.columns = append(t.columns, cells)
	}
	g.errors.tables[v] = t
	return t
}

// tableGlobal follows the address of an element or of its field to the table.
func tableGlobal(addr ssa.Value) *ssa.Global {
	if field, ok := addr.(*ssa.FieldAddr); ok {
		addr = field.X
	}
	if cell, ok := addr.(*ssa.IndexAddr); ok {
		g, _ := cell.X.(*ssa.Global)
		return g
	}
	return nil
}

// tableRead lowers an instruction that reads a fixed table. The element
// address is bound to the element's value, since the table never changes. The
// check, if any, is the bounds check of the index.
func (l *lowering) tableRead(env bindings, inst ssa.Instruction) (handled bool, check *Expr) {
	v, ok := inst.(ssa.Value)
	if !ok {
		return false, nil
	}
	switch x := inst.(type) {
	case *ssa.IndexAddr:
		g, ok := x.X.(*ssa.Global)
		if !ok {
			return false, nil
		}
		t := l.fixedTable(g)
		index := l.value(env, x.Index)
		if t == nil || index == nil {
			return false, nil
		}
		if check, ok = l.boundsCheck(len(t.columns[0]), index); !ok {
			return false, nil
		}
		var cells []*Expr
		for _, column := range t.columns {
			cells = append(cells, tableCell(column, index))
		}
		if check != nil {
			// The check reads the first column, which one that has no other
			// can use as its element.
			check.Args[0].Value = hex.EncodeToString(t.columns[0])
			if len(cells) == 1 {
				cells[0] = check
			}
		}
		if st, ok := t.elem.Underlying().(*types.Struct); ok {
			typ := l.typ(t.elem)
			if typ == "" {
				return false, nil
			}
			for i := range cells {
				cells[i] = cellValue(cells[i], l.typ(st.Field(i).Type()))
			}
			env[v] = &Expr{Op: "struct", Type: typ, Args: cells}
		} else {
			env[v] = cellValue(cells[0], l.typ(t.elem))
		}
		l.readsConstants(g)
		return true, check
	case *ssa.FieldAddr:
		if g := tableGlobal(x); g == nil || l.fixedTable(g) == nil || env[x.X] == nil {
			return false, nil
		}
		env[v] = l.field(env[x.X], x.Field)
		return true, nil
	case *ssa.UnOp:
		if x.Op != token.MUL {
			return false, nil
		}
		if g := tableGlobal(x.X); g == nil || l.fixedTable(g) == nil || env[x.X] == nil {
			return false, nil
		}
		env[v] = env[x.X]
		return true, nil
	}
	return false, nil
}

func cellValue(cell *Expr, typ string) *Expr {
	if typ != "bool" {
		return cell
	}
	return &Expr{Op: "!=", Type: "bool", Args: []*Expr{cell, {Op: "const", Type: "uint8", Value: "0"}}}
}

// tableCell looks up one column at an index inside the table.
func tableCell(column []byte, index *Expr) *Expr {
	padded := make([]byte, maxTable)
	copy(padded, column)
	if index.Type != "uint8" {
		index = &Expr{Op: "convert", Type: "uint8", Args: []*Expr{index}}
	}
	return &Expr{Op: "byte-table", Type: "uint8", Value: hex.EncodeToString(padded), Args: []*Expr{index}}
}

// boundsCheck reads a constant string with as many bytes as there are elements.
// It returns no check for an index that always fits. The index has to be no
// wider than an int, because its conversion to int could otherwise wrap into
// the table. A value too large for an int becomes negative and fails the check.
func (l *lowering) boundsCheck(length int, index *Expr) (check *Expr, ok bool) {
	if most, known := l.unsignedBound(index); known && most < uint64(length) {
		return nil, true
	}
	if goInteger(index.Type, l.p.Bits).width > l.p.Bits {
		return nil, false
	}
	if index.Type != "int" {
		index = &Expr{Op: "convert", Type: "int", Args: []*Expr{index}}
	}
	return indexedRead(&Expr{Op: "const", Type: "string", Value: strings.Repeat("00", length)}, index), true
}

// unsignedBound returns the largest value that e can have, when its form shows
// that it is not negative.
func (l *lowering) unsignedBound(e *Expr) (uint64, bool) {
	d := goInteger(e.Type, l.p.Bits)
	if d.width == 0 {
		return 0, false
	}
	most, known := uint64(1)<<(d.width-1)-1, false
	if !d.signed {
		most, known = most*2+1, true
	}
	literal := func(e *Expr) (uint64, bool) {
		if e.Op != "const" {
			return 0, false
		}
		n, err := strconv.ParseUint(e.Value, 10, 64)
		return n, err == nil
	}
	switch e.Op {
	case "const":
		return literal(e)
	case "convert":
		if n, ok := l.unsignedBound(e.Args[0]); ok && n <= most {
			return n, true
		}
	case "&":
		for _, a := range e.Args {
			if n, ok := literal(a); ok {
				return min(most, n), true
			}
		}
	case ">>":
		if n, ok := literal(e.Args[1]); ok && known {
			from, _ := l.unsignedBound(e.Args[0])
			return from >> min(n, 64), true
		}
	}
	return most, known
}
