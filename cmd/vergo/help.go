package main

import (
	"encoding/json"
	"fmt"
	"io"
	"maps"
	"slices"
	"strings"
)

const everydayHelp = `Vergo checks that your Go code follows a rule for every input.

See it work
  vergo demo                       watch Vergo find a bug in a small example

Rules written in Go. Only proofs need Lean.
  vergo scan                       find functions worth a rule and suggest one for each
  vergo rules                      list the RuleXxx functions in your _test.go files
  vergo try                        look for inputs that break them, also in code that
                                   Vergo cannot model
  vergo verify ./...               prove them for every input
                                   select rules by name with -run REGEXP

Go code tested against a Quint model, for services and protocols. Needs no Lean.
  vergo setup -quint               install Quint
  vergo init-quint                 create a small model and a service with a bug
  vergo connect -spec FILE -invariant NAME
                                   write the test that connects your model to your code
  vergo model add                  list ready-made parts for a model, such as a network
                                   that loses messages, and copy the ones you need
  vergo verify                     check the model, and the code against it

Your setup and code
  vergo setup                      install Lean and write a skill for coding agents
  vergo doctor                     check your Go, Lean and module setup
  vergo version                    show the installed version

Rules written in Lean, for what a Go rule cannot say
  vergo init                       create vergo.yaml
  vergo add ./pkg:Func --name ID   start a rule and a proof for a function
  vergo explain ID                 show what has to be proved
  vergo verify [ID ...]            check the proofs
  vergo status [ID ...]            show whether earlier results are still current

vergo help COMMAND explains a command. vergo help expert lists the rest.
These commands accept --json.`

const expertHelp = `Compare the compiled Go code with its Lean model
  vergo conform -target ID                     run both on many inputs
  vergo replay FILE                            rerun saved inputs
  vergo export -expect go|lean -out TEST FILE  save a reviewed difference as a Go test

Work on a Quint model and the test that connects it
  vergo model sim|verify -spec FILE            sample or check a model on its own
  vergo plan [ID ...]                          show the settings verify would use
  vergo inspect -target ID -test NAME          show the settings a test really uses
  vergo replay -target ID FILE                 replay a trace against the Go code
  vergo hunt -target ID [-time 10m]            search longer for bugs that verify misses
  vergo shrink -target ID FILE                 find fewer steps that fail the same way
  vergo regress add|list|check -target ID      keep reviewed traces as regression tests
  vergo temporal -spec FILE -property NAME     look into temporal properties with TLC

Work on one function without vergo.yaml
  vergo extract                                write the intermediate form as JSON
  vergo emit                                   write the Lean model
  vergo validate                               check the translation, without a rule
  vergo obligations                            export what has to be proved
  vergo check                                  check a proof
  vergo witness                                check that one input breaks a rule

vergo help COMMAND explains a command.`

// engineCommands work on one function and need no manifest.
var engineCommands = []string{"extract", "emit", "obligations", "validate", "check", "witness"}

func asksForHelp(arg string) bool {
	return arg == "-h" || arg == "-help" || arg == "--help"
}

func isJSONFlag(arg string) bool { return arg == "--json" }

func runHelp(args []string, w io.Writer) error {
	asJSON := slices.ContainsFunc(args, isJSONFlag)
	args = slices.DeleteFunc(slices.Clone(args), isJSONFlag)
	text := everydayHelp
	if len(args) != 0 {
		// A subcommand, as in vergo help model sim, has no page of its own.
		switch name := args[0]; {
		case name == "expert":
			text = expertHelp
		case name == "model":
			text = modelUsage
		case moduleHelp[name] != "":
			text = moduleHelp[name]
		case slices.Contains(engineCommands, name):
			text = usage
		case name == "help" || asksForHelp(name):
		default:
			if asJSON {
				args = append(args, "--json")
			}
			return unknownCommand(args, w)
		}
	}
	if asJSON {
		return json.NewEncoder(w).Encode(moduleResponse{Version: 1, Command: "help", Status: "ok", Result: map[string]string{"help": text}})
	}
	_, err := fmt.Fprintln(w, text)
	return err
}

// unknownCommand names the closest command, if one is close.
func unknownCommand(args []string, w io.Writer) error {
	name := args[0]
	message := fmt.Sprintf("unknown command %q", name)
	if best := closestCommand(name); best != "" {
		message += fmt.Sprintf(". Did you mean vergo %s?", best)
	} else {
		message += ". Run vergo help for the list of commands."
	}
	err := &moduleFailure{"unknown_command", message}
	if slices.ContainsFunc(args, isJSONFlag) {
		if e := json.NewEncoder(w).Encode(moduleResponse{Version: 1, Command: name, Status: "error", Error: err}); e != nil {
			return e
		}
	}
	return err
}

func closestCommand(name string) string {
	name = strings.ToLower(name)
	// Words people know from other tools.
	switch name {
	case "test", "fuzz":
		return "try"
	case "prove", "proof":
		return "verify"
	case "install":
		return "setup"
	case "list", "ls":
		return "rules"
	}
	best, distance := "", 3
	commands := append(slices.Sorted(maps.Keys(moduleHelp)), "help", "model")
	for _, command := range append(commands, engineCommands...) {
		// Two edits turn a three-letter word into almost anything.
		if d := editDistance(name, command); d < distance && d <= len(command)/3 {
			best, distance = command, d
		}
	}
	return best
}

// editDistance counts the insertions, deletions, replacements and swaps of
// neighboring letters between a and b.
func editDistance(a, b string) int {
	rows := make([][]int, len(a)+1)
	for i := range rows {
		rows[i] = make([]int, len(b)+1)
		rows[i][0] = i
	}
	for j := range rows[0] {
		rows[0][j] = j
	}
	for i := 1; i <= len(a); i++ {
		for j := 1; j <= len(b); j++ {
			replace := rows[i-1][j-1]
			if a[i-1] != b[j-1] {
				replace++
			}
			rows[i][j] = min(rows[i-1][j]+1, rows[i][j-1]+1, replace)
			if i > 1 && j > 1 && a[i-1] == b[j-2] && a[i-2] == b[j-1] {
				rows[i][j] = min(rows[i][j], rows[i-2][j-2]+1)
			}
		}
	}
	return rows[len(a)][len(b)]
}
