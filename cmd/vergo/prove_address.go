package main

import (
	_ "embed"
	"fmt"
	"regexp"
	"strings"

	"github.com/nickethier/vergo/internal/core"
)

//go:embed rule_address_links.lean
var ruleAddressLinks string

// repeatedLinks finds the parts of ruleAddressLinks about functions of which
// url.Parse has several copies.
var repeatedLinks = regexp.MustCompile(`(?ms)^--\[ (\w+): ([^\n]*)\n(.*?)^--\]\n`)

// addressParsers lists where the model of p has url.Parse.
func addressParsers(p *core.Program) []functionCopy {
	return functionCopies(p, "", []string{"net/url"}, "Parse")
}

func parsesAddresses(p *core.Program) bool { return len(addressParsers(p)) != 0 }

// withAddresses adds to a proof that url.Parse ends without a panic, and that it
// returns nil exactly if it fails. What is in the URL is only known for constants.
// The proof uses the libraries for escape and unescape, which withLibraries adds.
func withAddresses(p *core.Program, model, proof string) string {
	parsers := addressParsers(p)
	if len(parsers) == 0 {
		return proof
	}
	var facts strings.Builder
	constant, schemes := false, false
	shared, told := core.SharedCopies(p), map[string]bool{}
	for i, c := range parsers {
		// A copy for a constant has no other input than the answers of unknown calls.
		// These are no input if they depend only on the text, see core.SharedCopies.
		steady := c.program.World == 0
		if len(c.program.Inputs) != 2 && !steady || len(c.program.Inputs) != 1 && steady {
			constant = true
			continue
		}
		links := repeatedLinks.ReplaceAllStringFunc(ruleAddressLinks, func(part string) string {
			m := repeatedLinks.FindStringSubmatch(part)
			var all strings.Builder
			for _, name := range strings.Fields(m[2]) {
				place := m[1] + " " + firstPlace(shared, c.namespace+"."+name)
				if told[place] {
					continue
				}
				told[place] = true
				all.WriteString(strings.ReplaceAll(m[3], m[1], name))
			}
			return all.String()
		})
		links = strings.ReplaceAll(links, "theorem NS.", "theorem _root_.NS.")
		if steady {
			links = withoutAnswers.Replace(links)
			if joinsScheme(model) {
				links, schemes = links+ruleAddressSchemes, true
			}
		}
		links = strings.ReplaceAll(links, "NS", c.namespace)
		if len(shared) != 0 {
			links = copyPaths.ReplaceAllStringFunc(links, func(path string) string { return firstPlace(shared, path) })
		}
		own := fmt.Sprintf("RuleAddress%d", i)
		facts.WriteString("namespace " + own + "\n" + links + "end " + own + "\n")
	}
	if facts.Len() != 0 {
		options := "\nset_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 4000\n\n"
		if schemes && strings.Contains(model, "\ndef indexText (") {
			facts.WriteString(textFrom)
		}
		proof = strings.Replace(proof, "\n\n", options+facts.String()+"\n", 1)
	}
	if constant {
		return tryConstants(proof)
	}
	return proof
}

// withoutAnswers takes the answers of unknown calls out of ruleAddressLinks.
var withoutAnswers = strings.NewReplacer(
	" s x f", " s f", " request x f", " request f", "(scheme x : Text)", "(scheme : Text)", " (x : Text)", "", "(s x : Text)", "(s : Text)",
	"host small enough _ _", "host small enough _", "authority small enough _ _", "authority small enough _",
	"rest small enough escape _ _ _", "rest small enough escape _ _", "parsed small enough escape₁ _ _", "parsed small enough escape₁ _",
	"parses escapes₁ escapes₂ x", "parses escapes₁ escapes₂", "ends s x", "ends s", "address s x", "address s", "failure s x", "failure s",
	", if x has the answers of the calls that Vergo does not know", "")

var copyPaths = regexp.MustCompile(`\bCallee\d+(\.Callee\d+)*`)

// firstPlace returns where the model has the function at path.
func firstPlace(shared map[string]string, path string) string {
	for end := len(path); end > 0; end = strings.LastIndexByte(path[:end], '.') {
		if first := shared[path[:end]]; first != "" {
			return firstPlace(shared, first+path[end:])
		}
	}
	return path
}
