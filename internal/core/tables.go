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
	array := tableType(derefType(v.Type()))
	if array == nil {
		return nil
	}
	if t, ok := g.errors.tables[v]; ok {
		return t
	}
	value, _ := g.variable(v)
	t := newTable(array, value)
	g.errors.tables[v] = t
	return t
}

// tableFields lists the type of each column.
func tableFields(array *types.Array) (fields []types.Type, record bool) {
	st, record := array.Elem().Underlying().(*types.Struct)
	if !record {
		return []types.Type{array.Elem()}, false
	}
	for field := range st.Fields() {
		fields = append(fields, field.Type())
	}
	return fields, true
}

// tableType returns t if a table can hold its values.
func tableType(t types.Type) *types.Array {
	array, ok := t.Underlying().(*types.Array)
	if !ok || array.Len() < 1 || array.Len() > maxTable {
		return nil
	}
	fields, _ := tableFields(array)
	if len(fields) == 0 || slices.ContainsFunc(fields, func(t types.Type) bool { return !cellType(t) }) {
		return nil
	}
	return array
}

func newTable(array *types.Array, value *data) *fixedTable {
	if value == nil {
		return nil
	}
	t := &fixedTable{elem: array.Elem()}
	fields, record := tableFields(array)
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
	return t
}

// tableAt returns the table at an address: a package variable, or a local array
// that was computed from constants, also in a function that gets its address.
func (g *graph) tableAt(addr ssa.Value) *fixedTable {
	var value *data
	switch x := addr.(type) {
	case *ssa.Global:
		return g.fixedTable(x)
	case *ssa.Alloc:
		value = g.computedLocal(x)
	case *ssa.Parameter:
		if s := g.statics[x]; s != nil && len(s.from) == 0 {
			value = s.value.target()
		}
	}
	if value == nil {
		return nil
	}
	array := tableType(value.typ)
	if array == nil {
		return nil
	}
	return newTable(array, value)
}

// tableBase follows the address of an element or of its field to the table.
func (g *graph) tableBase(addr ssa.Value) *fixedTable {
	if field, ok := addr.(*ssa.FieldAddr); ok {
		addr = field.X
	}
	if cell, ok := addr.(*ssa.IndexAddr); ok {
		return g.tableAt(cell.X)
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
		t := l.tableAt(x.X)
		if t == nil {
			return false, nil
		}
		index := l.value(env, x.Index)
		if index == nil {
			return false, nil
		}
		check = l.boundsCheck(len(t.columns[0]), index)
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
		if g, ok := x.X.(*ssa.Global); ok {
			l.readsConstants(g)
		}
		return true, check
	case *ssa.FieldAddr:
		if l.tableBase(x) == nil || env[x.X] == nil {
			return false, nil
		}
		env[v] = l.field(env[x.X], x.Field)
		return true, nil
	case *ssa.UnOp:
		if x.Op != token.MUL {
			return false, nil
		}
		if l.tableBase(x.X) == nil || env[x.X] == nil {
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
// It returns nil for an index that always fits.
func (l *lowering) boundsCheck(length int, index *Expr) *Expr {
	if most, known := l.unsignedBound(index); known && most < uint64(length) {
		return nil
	}
	return indexedRead(&Expr{Op: "const", Type: "string", Value: strings.Repeat("00", length)}, intIndex(index, l.p.Bits))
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
	case "%":
		// Only for these does the form show a small bound.
		if n, ok := literal(e.Args[1]); ok && n != 0 && !d.signed {
			from, _ := l.unsignedBound(e.Args[0])
			return min(from, n-1), true
		}
	case "/":
		if n, ok := literal(e.Args[1]); ok && n != 0 && !d.signed {
			from, _ := l.unsignedBound(e.Args[0])
			return from / n, true
		}
	case "*", "+":
		if n, ok := literal(e.Args[1]); ok && !d.signed && n <= maxTable {
			from, _ := l.unsignedBound(e.Args[0])
			if from <= 1<<16 && (e.Op == "+" || from*n <= most) && from+n <= most {
				if e.Op == "+" {
					return from + n, true
				}
				return from * n, true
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
