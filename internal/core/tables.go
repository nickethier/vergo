package core

import (
	"encoding/hex"
	"go/ast"
	"go/constant"
	"go/token"
	"go/types"
	"slices"
	"strconv"

	"golang.org/x/tools/go/ssa"
)

// A fixed table is a package array of bytes, Booleans or structs of them, such
// as the first-byte table of unicode/utf8. Only its declaration sets it, to
// constants, so a read is a lookup in constant data. Each column holds one
// struct field, or the whole element when the element is not a struct.
type fixedTable struct {
	elem    types.Type
	columns [][]byte
	stored  map[cell]bool
}

type cell struct {
	column int
	index  int64
}

// maxTable is the number of entries that a byte can index.
const maxTable = 256

// cellType reports whether one column can hold values of type t.
func cellType(t types.Type) bool {
	basic, ok := t.Underlying().(*types.Basic)
	return ok && (basic.Kind() == types.Uint8 || basic.Kind() == types.Bool)
}

func newFixedTable(g *ssa.Global) *fixedTable {
	array, ok := derefType(g.Type()).Underlying().(*types.Array)
	if !ok || array.Len() < 1 || array.Len() > maxTable {
		return nil
	}
	t := &fixedTable{elem: array.Elem(), stored: map[cell]bool{}}
	columns := 1
	if st, ok := t.elem.Underlying().(*types.Struct); ok {
		columns = st.NumFields()
		for field := range st.Fields() {
			if !cellType(field.Type()) {
				return nil
			}
		}
	} else if !cellType(t.elem) {
		return nil
	}
	if columns == 0 {
		return nil
	}
	for range columns {
		t.columns = append(t.columns, make([]byte, array.Len()))
	}
	return t
}

// declare records the value that the declaration stores. Go builds a composite
// literal in a local variable, sets its elements to constants and copies it.
func (t *fixedTable) declare(val ssa.Value) bool {
	return t.literal(val, func(addr ssa.Value, elem ssa.Value) bool {
		column := 0
		if field, ok := addr.(*ssa.FieldAddr); ok {
			column, addr = field.Field, field.X
		}
		i, ok := constantIndex(addr)
		if !ok || i >= int64(len(t.columns[0])) {
			return false
		}
		if _, ok := elem.Type().Underlying().(*types.Struct); !ok {
			return t.set(column, i, elem)
		}
		return t.literal(elem, func(addr ssa.Value, val ssa.Value) bool {
			field, ok := addr.(*ssa.FieldAddr)
			return ok && t.set(field.Field, i, val)
		})
	})
}

// literal visits the stores that build a composite literal. All of them have
// to come before the copy, in the same block, and nothing else may use the
// local variable.
func (t *fixedTable) literal(val ssa.Value, visit func(addr, val ssa.Value) bool) bool {
	if c, ok := val.(*ssa.Const); ok {
		return c.Value == nil // The zero value of an array or struct.
	}
	load, ok := val.(*ssa.UnOp)
	if !ok || load.Op != token.MUL {
		return false
	}
	local, ok := load.X.(*ssa.Alloc)
	if !ok || local.Block() != load.Block() {
		return false
	}
	copied := slices.Index(load.Block().Instrs, ssa.Instruction(load))
	var stores func(addr ssa.Value) bool
	stores = func(addr ssa.Value) bool {
		for _, ref := range *addr.Referrers() {
			switch x := ref.(type) {
			case *ssa.DebugRef:
			case *ssa.IndexAddr:
				if !stores(x) {
					return false
				}
			case *ssa.FieldAddr:
				if !stores(x) {
					return false
				}
			case *ssa.Store:
				if x.Addr != addr || x.Block() != load.Block() || slices.Index(x.Block().Instrs, ssa.Instruction(x)) > copied || !visit(addr, x.Val) {
					return false
				}
			default:
				if ref != load {
					return false
				}
			}
		}
		return true
	}
	return stores(local)
}

func constantIndex(addr ssa.Value) (int64, bool) {
	cell, ok := addr.(*ssa.IndexAddr)
	if !ok {
		return 0, false
	}
	c, ok := cell.Index.(*ssa.Const)
	if !ok || c.Value == nil {
		return 0, false
	}
	i := c.Int64()
	return i, i >= 0
}

func (t *fixedTable) set(column int, i int64, val ssa.Value) bool {
	c, ok := val.(*ssa.Const)
	if !ok || c.Value == nil || t.stored[cell{column, i}] {
		return false
	}
	t.stored[cell{column, i}] = true
	switch c.Value.Kind() {
	case constant.Bool:
		if constant.BoolVal(c.Value) {
			t.columns[column][i] = 1
		}
	case constant.Int:
		t.columns[column][i] = byte(c.Uint64())
	default:
		return false
	}
	return true
}

func (g *graph) fixedTable(v *ssa.Global) *fixedTable {
	if v.Pkg == nil || newFixedTable(v) == nil {
		return nil
	}
	fixed, ok := g.errors.tables[v.Pkg]
	if !ok {
		fixed = fixedTables(v.Pkg)
		g.errors.tables[v.Pkg] = fixed
	}
	return fixed[v]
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

// fixedTables finds the tables of a package that only their own declaration
// sets. Any use other than reading an element, or the whole table, could lead
// to a write and disqualifies the table.
func fixedTables(pkg *ssa.Package) map[*ssa.Global]*fixedTable {
	buildPackage(pkg)
	fixed := map[*ssa.Global]*fixedTable{}
	for _, m := range pkg.Members {
		if v, ok := m.(*ssa.Global); ok {
			if t := newFixedTable(v); t != nil {
				fixed[v] = t
			}
		}
	}
	declared := map[*ssa.Global]bool{}
	start := pkg.Func("init")
	for _, f := range packageFunctions(pkg) {
		if decl, ok := f.Syntax().(*ast.FuncDecl); ok && decl.Body != nil && len(f.Blocks) == 0 {
			return nil // The SSA builder failed, so a write could go unseen.
		}
		for _, b := range f.Blocks {
			for _, inst := range b.Instrs {
				switch x := inst.(type) {
				case *ssa.IndexAddr:
					if v, ok := x.X.(*ssa.Global); ok && fixed[v] != nil && !onlyRead(x) {
						delete(fixed, v)
					}
					// The index cannot hold an address.
					continue
				case *ssa.UnOp:
					if x.Op == token.MUL {
						continue
					}
				case *ssa.Store:
					v, ok := x.Addr.(*ssa.Global)
					if ok && f == start && fixed[v] != nil && !declared[v] && fixed[v].declare(x.Val) {
						declared[v] = true
						continue
					}
				}
				for _, op := range inst.Operands(nil) {
					if v, ok := (*op).(*ssa.Global); ok {
						delete(fixed, v)
					}
				}
			}
		}
	}
	return fixed
}

// onlyRead reports whether an element's address is used only to read it.
func onlyRead(addr ssa.Value) bool {
	for _, ref := range *addr.Referrers() {
		switch x := ref.(type) {
		case *ssa.DebugRef:
		case *ssa.UnOp:
			if x.Op != token.MUL {
				return false
			}
		case *ssa.FieldAddr:
			if !onlyRead(x) {
				return false
			}
		default:
			return false
		}
	}
	return true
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
		most, known := l.unsignedBound(index)
		if !known || most >= uint64(len(t.columns[0])) {
			if goInteger(index.Type, l.p.Bits).width > l.p.Bits {
				return false, nil // Its conversion to int could wrap into the table.
			}
			check = l.boundsCheck(t.columns[0], index)
		}
		var cells []*Expr
		for _, column := range t.columns {
			cells = append(cells, tableCell(column, index))
		}
		if check != nil && len(cells) == 1 {
			cells[0] = check // The check already reads the element.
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
		l.p.Erased |= erasedTable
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

// boundsCheck reads the column as a constant string, whose bounds are the same
// as the table's. The index is no wider than an int, so a value too large for an
// int becomes negative and still fails the check.
func (l *lowering) boundsCheck(column []byte, index *Expr) *Expr {
	if index.Type != "int" {
		index = &Expr{Op: "convert", Type: "int", Args: []*Expr{index}}
	}
	return indexedRead(&Expr{Op: "const", Type: "string", Value: hex.EncodeToString(column)}, index)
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
