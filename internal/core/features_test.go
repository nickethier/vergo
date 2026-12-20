package core

import (
	"go/types"
	"testing"
)

func TestFeatures(t *testing.T) {
	if err := validateFeatures(features); err != nil {
		t.Fatal(err)
	}
	for _, bad := range [][]FeatureInfo{
		{{ID: "type.bool", Group: GroupTypes, Title: "a", Spec: "b"}, {ID: "type.bool", Group: GroupTypes, Title: "a", Spec: "b"}},
		{{ID: "bool", Group: GroupTypes, Title: "a", Spec: "b"}},
		{{ID: "type.bool", Group: "Other", Title: "a", Spec: "b"}},
		{{ID: "type.bool", Group: GroupTypes, Spec: "b"}},
	} {
		if validateFeatures(bad) == nil {
			t.Errorf("accepted %+v", bad)
		}
	}
	if f, ok := LookupFeature(FeatureGo); !ok || f.Group != GroupStatements {
		t.Fatalf("LookupFeature(%q) = %+v, %v", FeatureGo, f, ok)
	}
	if _, ok := LookupFeature("stmt.unknown"); ok {
		t.Fatal("found unknown feature")
	}
}

func TestTypeFeature(t *testing.T) {
	u64 := types.Typ[types.Uint64]
	for _, tc := range []struct {
		typ  types.Type
		want Feature
	}{
		{types.Typ[types.Bool], FeatureBool},
		{u64, FeatureInt},
		{types.Typ[types.Float32], FeatureFloat},
		{types.Typ[types.Complex128], FeatureComplex},
		{types.Typ[types.String], FeatureString},
		{types.Typ[types.UnsafePointer], FeatureUnsafePointer},
		{types.NewSlice(types.Typ[types.String]), FeatureSlice},
		{types.NewArray(u64, 2), FeatureArray},
		{types.NewMap(u64, u64), FeatureMap},
		{types.NewChan(types.SendRecv, u64), FeatureChan},
		{types.NewPointer(u64), FeaturePointer},
		{types.NewStruct(nil, nil), FeatureStruct},
		{types.NewSignatureType(nil, nil, nil, nil, nil, false), FeatureClosure},
		{types.NewInterfaceType(nil, nil), FeatureInterface},
		{types.Universe.Lookup("error").Type(), FeatureError},
	} {
		if got := typeFeature(tc.typ); got != tc.want {
			t.Errorf("typeFeature(%s) = %q, want %q", tc.typ, got, tc.want)
		}
		if _, ok := LookupFeature(tc.want); !ok {
			t.Errorf("%q is not a registered feature", tc.want)
		}
	}
	for msg, want := range map[string]Feature{
		`invalid type "error.nonNil"`:                      FeatureError,
		"potential runtime failure after a write":          FeaturePanic,
		"unsupported argument *uint64":                     FeaturePointer,
		"callee 0: incompatible scalar or snapshot helper": FeatureCall,
		"unsupported generic loop input string":            FeatureFor,
		"something else entirely":                          "",
	} {
		if got := messageFeature(msg); got != want {
			t.Errorf("messageFeature(%q) = %q, want %q", msg, got, want)
		}
	}
	for name, want := range builtinFeatures {
		if _, ok := LookupFeature(want); !ok {
			t.Errorf("builtin %s maps to unregistered feature %q", name, want)
		}
	}
}
