package itf

import "testing"

func TestRejectAmbiguousTraceHeaders(t *testing.T) {
	for _, input := range []string{
		`{"#meta":{"vergo": {"test":"bad"}},"#meta":{},"states":[]}`,
		`{"#Meta":{},"states":[]}`,
		`{"#meta":{"Vergo":{}},"states":[]}`,
		`{"#meta":{"vergo":null},"states":[]}`,
		`{"#meta":{"vergo":{},"vergo":{}},"states":[]}`,
		`{"#meta":{"vergo":{"test":"bad","test":"good"}},"states":[]}`,
		`{"states":[],"States":[]}`,
		`{"states":[],"states":[]}`,
		"{\"states\":[],\"#meta\":{\"note\":\"\xff\"}}",
	} {
		if _, err := Parse([]byte(input)); err == nil {
			t.Errorf("accepted %s", input)
		}
	}
}
