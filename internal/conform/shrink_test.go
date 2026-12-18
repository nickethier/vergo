package conform

import (
	"reflect"
	"slices"
	"testing"
)

func TestMinimizeBudget(t *testing.T) {
	original := Example{Initial: []string{"true", "-9223372036854775808"}, Actions: []Action{
		{Method: "skip"}, {Method: "setup"}, {Method: "skip"}, {Method: "fail", Args: []string{"18446744073709551615"}},
	}}
	admit := func(x Example) (bool, error) {
		return len(x.Actions) >= 2 && x.Actions[0].Method == "setup" && x.Actions[len(x.Actions)-1].Method == "fail" && x.Initial[1] != "0", nil
	}
	for range 2 {
		got, n, err := Minimize(original, 64, admit)
		if err != nil || n > 64 || !slices.Equal(got.Initial, []string{"false", "-1"}) || !reflect.DeepEqual(got.Actions, []Action{{Method: "setup"}, {Method: "fail", Args: []string{"0"}}}) {
			t.Fatal(got, n, err)
		}
	}
	got, n, err := Minimize(original, 1, admit)
	if n != 1 || err != nil || !reflect.DeepEqual(got, original) || len(original.Actions) != 4 || original.Initial[0] != "true" {
		t.Fatal(got, n, err)
	}
}
