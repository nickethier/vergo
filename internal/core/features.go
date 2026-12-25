package core

import (
	"fmt"
	"slices"
	"strings"
)

// Feature names one Go language feature, in the sense of a section or
// construct of the Go specification. Feature IDs are stable: rejections,
// conformance probes and docs/language-coverage.md refer to them by ID.
type Feature string

// FeatureInfo describes a feature for reports. Spec is the anchor of the
// closest section of https://go.dev/ref/spec.
type FeatureInfo struct {
	ID    Feature
	Group string
	Title string
	Spec  string
}

// Feature groups, in report order.
const (
	GroupTypes       = "Types"
	GroupExpressions = "Expressions and builtins"
	GroupStatements  = "Statements and control flow"
	GroupFunctions   = "Functions and calls"
	GroupDecls       = "Declarations"
)

var featureGroups = []string{GroupTypes, GroupExpressions, GroupStatements, GroupFunctions, GroupDecls}

const (
	FeatureBool          Feature = "type.bool"
	FeatureInt           Feature = "type.int"
	FeatureFloat         Feature = "type.float"
	FeatureComplex       Feature = "type.complex"
	FeatureString        Feature = "type.string"
	FeatureArray         Feature = "type.array"
	FeatureSlice         Feature = "type.slice"
	FeatureStruct        Feature = "type.struct"
	FeaturePointer       Feature = "type.pointer"
	FeatureMap           Feature = "type.map"
	FeatureInterface     Feature = "type.interface"
	FeatureError         Feature = "type.error"
	FeatureChan          Feature = "type.chan"
	FeatureUnsafePointer Feature = "type.unsafe_pointer"

	FeatureIntArith         Feature = "expr.int_arith"
	FeatureFloatArith       Feature = "expr.float_arith"
	FeatureConversion       Feature = "expr.conversion"
	FeatureCompositeLiteral Feature = "expr.composite_literal"
	FeatureSliceExpr        Feature = "expr.slice"
	FeatureMinMax           Feature = "builtin.min_max"
	FeatureLen              Feature = "builtin.len"
	FeatureAppendCopy       Feature = "builtin.append_copy"
	FeatureCap              Feature = "builtin.cap"
	FeatureClear            Feature = "builtin.clear"
	FeatureDelete           Feature = "builtin.delete"
	FeatureNew              Feature = "builtin.new"
	FeaturePrint            Feature = "builtin.print"
	FeatureComplexBuiltins  Feature = "builtin.complex"

	FeatureIf          Feature = "stmt.if"
	FeatureSwitch      Feature = "stmt.switch"
	FeatureFor         Feature = "stmt.for"
	FeatureGoto        Feature = "stmt.goto"
	FeatureRangeSlice  Feature = "stmt.range_slice"
	FeatureRangeString Feature = "stmt.range_string"
	FeatureRangeInt    Feature = "stmt.range_int"
	FeatureRangeMap    Feature = "stmt.range_map"
	FeatureRangeFunc   Feature = "stmt.range_func"
	FeatureGo          Feature = "stmt.go"
	FeatureChanOps     Feature = "stmt.chan_ops"
	FeatureSelect      Feature = "stmt.select"
	FeatureDefer       Feature = "stmt.defer"
	FeaturePanic       Feature = "stmt.panic"
	FeatureRecover     Feature = "stmt.recover"

	FeatureCall          Feature = "func.call"
	FeatureMethod        Feature = "func.method"
	FeatureInterfaceCall Feature = "func.interface_call"
	FeatureClosure       Feature = "func.closure"
	FeatureRecursion     Feature = "func.recursion"
	FeatureVariadic      Feature = "func.variadic"
	FeatureGeneric       Feature = "func.generic"
	FeatureNoBody        Feature = "func.no_body"

	FeatureConst  Feature = "decl.const"
	FeatureGlobal Feature = "decl.global"
)

var features = []FeatureInfo{
	{FeatureBool, GroupTypes, "bool", "Boolean_types"},
	{FeatureInt, GroupTypes, "Sized integers, int, uint and uintptr", "Numeric_types"},
	{FeatureFloat, GroupTypes, "float32 and float64", "Numeric_types"},
	{FeatureComplex, GroupTypes, "complex64 and complex128", "Numeric_types"},
	{FeatureString, GroupTypes, "string", "String_types"},
	{FeatureArray, GroupTypes, "Arrays", "Array_types"},
	{FeatureSlice, GroupTypes, "Slices", "Slice_types"},
	{FeatureStruct, GroupTypes, "Structs", "Struct_types"},
	{FeaturePointer, GroupTypes, "Pointers", "Pointer_types"},
	{FeatureMap, GroupTypes, "Maps", "Map_types"},
	{FeatureInterface, GroupTypes, "Interfaces", "Interface_types"},
	{FeatureError, GroupTypes, "error", "Errors"},
	{FeatureChan, GroupTypes, "Channels", "Channel_types"},
	{FeatureUnsafePointer, GroupTypes, "unsafe.Pointer", "Package_unsafe"},

	{FeatureIntArith, GroupExpressions, "Integer arithmetic, bitwise and comparison operators", "Arithmetic_operators"},
	{FeatureFloatArith, GroupExpressions, "Floating-point arithmetic and conversions", "Floating_point_operators"},
	{FeatureConversion, GroupExpressions, "Conversions", "Conversions"},
	{FeatureCompositeLiteral, GroupExpressions, "Composite literals", "Composite_literals"},
	{FeatureSliceExpr, GroupExpressions, "Slice expressions, including s[a:b:c]", "Slice_expressions"},
	{FeatureMinMax, GroupExpressions, "min and max", "Min_and_max"},
	{FeatureLen, GroupExpressions, "len", "Length_and_capacity"},
	{FeatureAppendCopy, GroupExpressions, "append and copy", "Appending_and_copying_slices"},
	{FeatureCap, GroupExpressions, "cap", "Length_and_capacity"},
	{FeatureClear, GroupExpressions, "clear", "Clear"},
	{FeatureDelete, GroupExpressions, "delete", "Deletion_of_map_elements"},
	{FeatureNew, GroupExpressions, "new", "Allocation"},
	{FeaturePrint, GroupExpressions, "print and println", "Bootstrapping"},
	{FeatureComplexBuiltins, GroupExpressions, "complex, real and imag", "Manipulating_complex_numbers"},

	{FeatureIf, GroupStatements, "if and else", "If_statements"},
	{FeatureSwitch, GroupStatements, "Expression switches", "Switch_statements"},
	{FeatureFor, GroupStatements, "for loops, break and continue", "For_statements"},
	{FeatureGoto, GroupStatements, "goto and labels", "Goto_statements"},
	{FeatureRangeSlice, GroupStatements, "range over slices and arrays", "For_range"},
	{FeatureRangeString, GroupStatements, "range over strings", "For_range"},
	{FeatureRangeInt, GroupStatements, "range over integers", "For_range"},
	{FeatureRangeMap, GroupStatements, "range over maps", "For_range"},
	{FeatureRangeFunc, GroupStatements, "range over functions (iterators)", "For_range"},
	{FeatureGo, GroupStatements, "go statements", "Go_statements"},
	{FeatureChanOps, GroupStatements, "Channel send and receive", "Send_statements"},
	{FeatureSelect, GroupStatements, "select", "Select_statements"},
	{FeatureDefer, GroupStatements, "defer", "Defer_statements"},
	{FeaturePanic, GroupStatements, "panic and run-time panics", "Handling_panics"},
	{FeatureRecover, GroupStatements, "recover", "Handling_panics"},

	{FeatureCall, GroupFunctions, "Direct calls and multiple results", "Calls"},
	{FeatureMethod, GroupFunctions, "Methods with value and pointer receivers", "Method_declarations"},
	{FeatureInterfaceCall, GroupFunctions, "Interface method calls", "Method_sets"},
	{FeatureClosure, GroupFunctions, "Function values and closures", "Function_literals"},
	{FeatureRecursion, GroupFunctions, "Recursion", "Function_declarations"},
	{FeatureVariadic, GroupFunctions, "Variadic functions", "Passing_arguments_to_..._parameters"},
	{FeatureGeneric, GroupFunctions, "Generic functions", "Instantiations"},
	{FeatureNoBody, GroupFunctions, "Functions without a Go body (assembly)", "Function_declarations"},

	{FeatureConst, GroupDecls, "Constants", "Constant_declarations"},
	{FeatureGlobal, GroupDecls, "Package-level variables", "Variable_declarations"},
}

// Features returns every feature in report order.
func Features() []FeatureInfo { return slices.Clone(features) }

// FeatureGroups returns the feature groups in report order.
func FeatureGroups() []string { return slices.Clone(featureGroups) }

// LookupFeature returns the description of a feature ID.
func LookupFeature(id Feature) (FeatureInfo, bool) {
	i := slices.IndexFunc(features, func(f FeatureInfo) bool { return f.ID == id })
	if i < 0 {
		return FeatureInfo{}, false
	}
	return features[i], true
}

func validateFeatures(list []FeatureInfo) error {
	seen := map[Feature]bool{}
	for _, f := range list {
		prefix, _, ok := strings.Cut(string(f.ID), ".")
		if !ok || prefix == "" || seen[f.ID] || f.Title == "" || f.Spec == "" || !slices.Contains(featureGroups, f.Group) {
			return fmt.Errorf("invalid or duplicate feature %q", f.ID)
		}
		seen[f.ID] = true
	}
	return nil
}
