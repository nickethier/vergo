package itf

import "testing"

func TestExecutionSHA256(t *testing.T) {
	hash := func(data string) string {
		t.Helper()
		tr, err := Parse([]byte(data))
		if err != nil {
			t.Fatal(err)
		}
		return tr.ExecutionSHA256()
	}
	want := hash(`{"states":[{},{"mbt::actionTaken":"add","mbt::nondetPicks":{"n":2},"ids":{"#set":[1,2]}}]}`)
	if got := hash(`{"#meta":{"seed":"42"},"states":[{},{"#meta":{"index":9},"ids":{"#set":[2,1]},"mbt::nondetPicks":{"n":{"tag":"Some","value":{"#bigint":"2"}}},"mbt::actionTaken":"add"}]}`); got != want {
		t.Fatal("metadata or encoding changed execution identity")
	}
	for _, other := range []string{
		`{"states":[{},{"mbt::actionTaken":"add","mbt::nondetPicks":{"n":3},"ids":{"#set":[1,2]}}]}`,
		`{"states":[{},{"mbt::actionTaken":"add","mbt::nondetPicks":{"n":2},"ids":[1,2]}]}`,
		`{"states":[{},{"mbt::actionTaken":"del","mbt::nondetPicks":{"n":2},"ids":{"#set":[1,2]}}]}`,
		`{"states":[{"mbt::actionTaken":"add","mbt::nondetPicks":{"n":2},"ids":{"#set":[1,2]}},{}]}`,
	} {
		if hash(other) == want {
			t.Errorf("distinct execution matched: %s", other)
		}
	}
}
