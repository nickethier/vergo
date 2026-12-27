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
func withAddresses(p *core.Program, proof string) string {
	parsers := addressParsers(p)
	if len(parsers) == 0 {
		return proof
	}
	var facts strings.Builder
	constant := false
	for i, c := range parsers {
		// A copy for a constant has only the answers of unknown calls as its input.
		if len(c.program.Inputs) != 2 {
			constant = true
			continue
		}
		links := repeatedLinks.ReplaceAllStringFunc(ruleAddressLinks, func(part string) string {
			m := repeatedLinks.FindStringSubmatch(part)
			var all strings.Builder
			for _, name := range strings.Fields(m[2]) {
				all.WriteString(strings.ReplaceAll(m[3], m[1], name))
			}
			return all.String()
		})
		links = strings.ReplaceAll(links, "theorem NS.", "theorem _root_.NS.")
		own := fmt.Sprintf("RuleAddress%d", i)
		facts.WriteString("namespace " + own + "\n" + strings.ReplaceAll(links, "NS", c.namespace) + "end " + own + "\n")
	}
	if facts.Len() != 0 {
		options := "\nset_option linter.unusedVariables false\nset_option maxHeartbeats 1000000\nset_option maxRecDepth 4000\n\n"
		proof = strings.Replace(proof, "\n\n", options+facts.String()+"\n", 1)
	}
	if constant {
		return tryConstants(proof)
	}
	return proof
}
