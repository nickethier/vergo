package core_test

import (
	"bytes"
	"encoding/json"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"testing"
)

// The original fixtures live in a nested module. Run their compiled Go
// bodies once per batch on the host. Move uses fixed-width uint64 fields,
// so these outputs are also a valid oracle for the 386 extraction.
func nativeTransfer(t *testing.T, inputs [][4]uint64) [][6]uint64 {
	t.Helper()
	const src = `package main
import (
 "encoding/json"
 "os"
 "example.org/goleanspike"
)
func flag(ok bool) uint64 {if ok {return 1};return 0}
func main() {
 var input [][4]uint64
 if err:=json.NewDecoder(os.Stdin).Decode(&input);err!=nil {panic(err)}
 output:=make([][6]uint64,len(input))
 for i,x:=range input {
  p:=fixtures.Pool{A:x[0],B:x[1]}
  q,one:=fixtures.Move(p,x[2])
  r,first,second:=fixtures.MoveTwice(p,x[2],x[3])
  if one!=first {panic("inconsistent first decision")}
  output[i]=[6]uint64{q.A,q.B,flag(first),r.A,r.B,flag(second)}
 }
 if err:=json.NewEncoder(os.Stdout).Encode(output);err!=nil {panic(err)}
}`
	file := filepath.Join(t.TempDir(), "oracle.go")
	if err := os.WriteFile(file, []byte(src), 0600); err != nil {
		t.Fatal(err)
	}
	data, err := json.Marshal(inputs)
	if err != nil {
		t.Fatal(err)
	}
	cmd := exec.Command("go", "run", file)
	cmd.Dir = "../../research/fixtures"
	cmd.Env = append(os.Environ(), "GOWORK=off", "GOOS="+runtime.GOOS, "GOARCH="+runtime.GOARCH)
	cmd.Stdin = bytes.NewReader(data)
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		t.Fatalf("native Go oracle: %v %s", err, &stderr)
	}
	var results [][6]uint64
	if err := json.Unmarshal(out, &results); err != nil || len(results) != len(inputs) {
		t.Fatalf("oracle output: %v, got %d rows, want %d", err, len(results), len(inputs))
	}
	return results
}
