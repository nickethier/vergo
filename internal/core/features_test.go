package core

import "testing"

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
