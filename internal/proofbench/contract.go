// Package proofbench defines the isolated experimental workload and protocol.
// None of its data is accepted as verification evidence.
package proofbench

import (
	_ "embed"
	"encoding/json"
	"fmt"
)

//go:embed corpus.json
var manifest []byte

type Case struct {
	Name     string `json:"name"`
	Dir      string `json:"dir"`
	Expected string `json:"expected"`
	Group    string `json:"group"`
}

func Cases() []Case {
	var cases []Case
	if err := json.Unmarshal(manifest, &cases); err != nil {
		panic(err)
	}
	seen := map[string]bool{}
	for _, c := range cases {
		if c.Name == "" || seen[c.Name] || c.Dir == "" || (c.Group != "scalar" && c.Group != "service") || (c.Expected != "proved" && c.Expected != "broken") {
			panic(fmt.Sprintf("invalid case %v", c))
		}
		seen[c.Name] = true
	}
	return cases
}

// Nodes are topologically ordered. Sort is bool, u8 or u64. Value holds
// a decimal argument index, an unsigned decimal literal, true or false.
type Node struct {
	Op    string `json:"op"`
	Sort  string `json:"sort"`
	Args  []int  `json:"args"`
	Value string `json:"value"`
}
type Goal struct {
	Name   string   `json:"name"`
	Inputs []string `json:"inputs"`
	Nodes  []Node   `json:"nodes"`
	Root   int      `json:"root"`
}
type Request struct {
	Mode   string `json:"mode"`
	Goal   Goal   `json:"goal"`
	Source string `json:"source"`
}
type Response struct {
	Status  string `json:"status"`
	BuildNS int64  `json:"build_ns"`
	ProofNS int64  `json:"proof_ns"`
	CheckNS int64  `json:"check_ns"`
	Detail  string `json:"detail"`
}
