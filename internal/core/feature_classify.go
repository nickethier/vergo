package core

import (
	"go/ast"
	"go/token"
	"go/types"
	"strings"

	"golang.org/x/tools/go/ssa"
)

// typeFeature names the language feature a rejected Go type belongs to.
// Composite types report their outermost constructor, which is the part
// the boundary rejected.
func typeFeature(t types.Type) Feature {
	if t == nil {
		return ""
	}
	if isError(t) {
		return FeatureError
	}
	switch u := t.Underlying().(type) {
	case *types.Basic:
		switch info := u.Info(); {
		case u.Kind() == types.UnsafePointer:
			return FeatureUnsafePointer
		case info&types.IsComplex != 0:
			return FeatureComplex
		case info&types.IsFloat != 0:
			return FeatureFloat
		case info&types.IsString != 0:
			return FeatureString
		case info&types.IsBoolean != 0:
			return FeatureBool
		case info&types.IsInteger != 0:
			return FeatureInt
		}
	case *types.Chan:
		return FeatureChan
	case *types.Map:
		return FeatureMap
	case *types.Slice:
		return FeatureSlice
	case *types.Array:
		return FeatureArray
	case *types.Struct:
		return FeatureStruct
	case *types.Pointer:
		return FeaturePointer
	case *types.Signature:
		return FeatureClosure
	case *types.Interface:
		return FeatureInterface
	case *types.TypeParam:
		return FeatureGeneric
	}
	return ""
}

// numericFeature reports float or complex operands, which few instructions
// support, ahead of the instruction's own feature.
func numericFeature(values ...ssa.Value) Feature {
	for _, v := range values {
		if v == nil {
			continue
		}
		if f := typeFeature(v.Type()); f == FeatureFloat {
			return FeatureFloatArith
		} else if f == FeatureComplex {
			return f
		}
	}
	return ""
}

var builtinFeatures = map[string]Feature{
	"len":            FeatureLen,
	"cap":            FeatureCap,
	"append":         FeatureAppendCopy,
	"put":            FeatureSlice,
	sortedList:       FeatureSlice,
	"copy":           FeatureAppendCopy,
	"clear":          FeatureClear,
	"delete":         FeatureDelete,
	"min":            FeatureMinMax,
	"max":            FeatureMinMax,
	"print":          FeaturePrint,
	"println":        FeaturePrint,
	"complex":        FeatureComplexBuiltins,
	"real":           FeatureComplexBuiltins,
	"imag":           FeatureComplexBuiltins,
	"recover":        FeatureRecover,
	"panic":          FeaturePanic,
	"Sizeof":         FeatureUnsafePointer,
	"Alignof":        FeatureUnsafePointer,
	"Offsetof":       FeatureUnsafePointer,
	"Add":            FeatureUnsafePointer,
	"Slice":          FeatureUnsafePointer,
	"SliceData":      FeatureUnsafePointer,
	"String":         FeatureUnsafePointer,
	"StringData":     FeatureUnsafePointer,
	"ssa:wrapnilchk": FeaturePointer,
}

// instructionFeature names the language feature behind a rejected SSA
// instruction. msg is the rejection reason, which disambiguates the few
// instructions that serve several features. It returns "" when no feature
// fits, which scan reports as an untagged blocker.
func instructionFeature(i ssa.Instruction, msg string) Feature {
	if c, ok := i.(*ssa.MakeClosure); ok {
		if fn, ok := c.Fn.(*ssa.Function); ok && fn.Synthetic == "range-over-func yield" {
			return FeatureRangeFunc
		}
	}
	switch {
	case strings.Contains(msg, "unwind"):
		return FeatureDefer
	case strings.Contains(msg, "recursi"):
		return FeatureRecursion
	case strings.Contains(msg, "irreducible") || strings.Contains(msg, "cycle outside loop header"):
		return FeatureGoto
	case strings.Contains(msg, "map iteration"), msg == rangeTwice, msg == rangeOther, msg == rangeInCallee:
		return FeatureRangeMap
	case msg == changesHeldMap:
		return FeatureMap
	case msg == staleElement:
		return FeatureSlice
	case strings.Contains(msg, "closure"), strings.Contains(msg, "capture"), strings.Contains(msg, "callback"):
		return FeatureClosure
	}
	switch i := i.(type) {
	case *ssa.Go:
		return FeatureGo
	case *ssa.Select:
		return FeatureSelect
	case *ssa.Send:
		return FeatureChanOps
	case *ssa.MakeChan:
		return FeatureChan
	case *ssa.Defer, *ssa.RunDefers:
		return FeatureDefer
	case *ssa.Panic:
		return FeaturePanic
	case *ssa.MakeClosure:
		return FeatureClosure
	case *ssa.Store:
		// The address, not the stored value, decides what kind of write it is.
		switch a := i.Addr.(type) {
		case *ssa.Global:
			return FeatureGlobal
		case *ssa.IndexAddr:
			return elementFeature(a)
		case *ssa.FieldAddr:
			return FeatureStruct
		}
		return FeaturePointer
	case *ssa.UnOp:
		if i.Op == token.ARROW {
			return FeatureChanOps
		}
		if _, ok := i.X.(*ssa.Global); ok {
			return FeatureGlobal
		}
		if f := numericFeature(i.X); f != "" {
			return f
		}
		if i.Op == token.MUL {
			return FeaturePointer
		}
		return FeatureIntArith
	case *ssa.BinOp:
		if f := numericFeature(i.X, i.Y); f != "" {
			return f
		}
		if holdsFloat(i.X.Type()) {
			return FeatureFloatArith
		}
		switch f := typeFeature(i.X.Type()); f {
		case FeatureInterface, FeatureError, FeaturePointer, FeatureClosure, FeatureMap, FeatureSlice, FeatureChan:
			return f
		}
		if stringConcat(i) {
			return FeatureString
		}
		return FeatureIntArith
	case *ssa.Convert:
		if f := numericFeature(i, i.X); f != "" {
			return f
		}
		return FeatureConversion
	case *ssa.ChangeType, *ssa.SliceToArrayPointer:
		return FeatureConversion
	case *ssa.Alloc:
		if i.Comment == "new" {
			return FeatureNew
		}
		if i.Comment == "complit" || i.Comment == "slicelit" {
			return FeatureCompositeLiteral
		}
		if i.Comment == "varargs" {
			array := i.Type().Underlying().(*types.Pointer).Elem().Underlying().(*types.Array)
			if types.IsInterface(array.Elem()) {
				return FeatureInterface // The arguments of a ...any parameter.
			}
		}
		return FeaturePointer
	case *ssa.Range:
		return rangeFeature(i.X.Type())
	case *ssa.Next:
		if i.IsString {
			return FeatureRangeString
		}
		return FeatureRangeMap
	case *ssa.MakeMap, *ssa.MapUpdate:
		return FeatureMap
	case *ssa.Lookup:
		return typeFeature(i.X.Type())
	case *ssa.MakeSlice:
		return FeatureSlice
	case *ssa.Slice:
		return FeatureSliceExpr
	case *ssa.Index:
		return typeFeature(i.X.Type())
	case *ssa.IndexAddr:
		return elementFeature(i)
	case *ssa.Field, *ssa.FieldAddr:
		return FeatureStruct
	case *ssa.TypeAssert, *ssa.MakeInterface, *ssa.ChangeInterface:
		return FeatureInterface
	case *ssa.Phi:
		// A loop-carried value of a type loops cannot carry names its type.
		switch f := typeFeature(i.Type()); f {
		case FeatureInt, FeatureBool, "":
			return FeatureFor
		default:
			return f
		}
	case *ssa.If, *ssa.Jump:
		return FeatureFor
	case *ssa.Return:
		return FeatureCall
	case ssa.CallInstruction:
		return callFeature(i.Common())
	}
	return ""
}

// elementFeature names the feature behind the address of an element. A package
// table is a variable first, whatever its elements are.
func elementFeature(i *ssa.IndexAddr) Feature {
	if _, ok := i.X.(*ssa.Global); ok {
		return FeatureGlobal
	}
	return typeFeature(derefType(i.X.Type()))
}

// derefType looks through a pointer to an array, which IndexAddr accepts.
func derefType(t types.Type) types.Type {
	if p, ok := t.Underlying().(*types.Pointer); ok {
		return p.Elem()
	}
	return t
}

func rangeFeature(t types.Type) Feature {
	switch u := t.Underlying().(type) {
	case *types.Map:
		return FeatureRangeMap
	case *types.Basic:
		if u.Info()&types.IsString != 0 {
			return FeatureRangeString
		}
	case *types.Signature:
		return FeatureRangeFunc
	}
	return FeatureRangeSlice
}

func callFeature(c *ssa.CallCommon) Feature {
	if c.IsInvoke() {
		if isError(c.Value.Type()) {
			return FeatureError
		}
		return FeatureInterfaceCall
	}
	switch v := c.Value.(type) {
	case *ssa.Builtin:
		return builtinFeatures[v.Name()]
	case *ssa.Function:
		switch {
		case v.Signature.Variadic():
			return FeatureVariadic
		case len(v.TypeArgs()) > 0:
			return FeatureGeneric
		case missingBody(v):
			return FeatureNoBody
		case v.Signature.Recv() != nil:
			return FeatureMethod
		}
		return FeatureCall
	case *ssa.MakeClosure:
		return FeatureClosure
	}
	return FeatureClosure
}

// missingBody reports a function that Go declares without a body. A function
// of a package that is not built yet has no blocks either, so ask its source.
func missingBody(f *ssa.Function) bool {
	if decl, ok := f.Syntax().(*ast.FuncDecl); ok {
		return decl.Body == nil
	}
	return f.Blocks == nil && f.Synthetic == ""
}

// messageFeature classifies the few rejections that are raised away from a
// single instruction, from the Go type their message names.
func messageFeature(msg string) Feature {
	switch {
	case strings.Contains(msg, "slice expression that may use spare capacity"):
		return FeatureSliceExpr
	case strings.Contains(msg, "append to a slice"), strings.Contains(msg, "two appends"):
		return FeatureAppendCopy
	case strings.Contains(msg, "floating-point"):
		return FeatureFloatArith
	case strings.Contains(msg, errorFlag):
		return FeatureError
	case strings.Contains(msg, "missing SSA body"):
		return FeatureNoBody
	case strings.Contains(msg, "recursi"):
		return FeatureRecursion
	case strings.Contains(msg, "potential runtime failure"), strings.Contains(msg, "unchecked slice index"):
		return FeaturePanic
	case strings.Contains(msg, "requires a leading integer slice"), strings.Contains(msg, "slice made in an unsupported context"), strings.Contains(msg, "store to a slice"), strings.Contains(msg, "may have overwritten"), strings.Contains(msg, elementOverwritten), strings.Contains(msg, "slice in memory"), strings.Contains(msg, "store to read-only slice"):
		return FeatureSlice
	case strings.Contains(msg, "unsupported argument *"), strings.Contains(msg, "unsupported result *"), strings.Contains(msg, "memory boundary"):
		return FeaturePointer
	case strings.Contains(msg, "call"), strings.Contains(msg, "helper"):
		return FeatureCall
	case strings.Contains(msg, "loop"):
		return FeatureFor
	}
	return ""
}
