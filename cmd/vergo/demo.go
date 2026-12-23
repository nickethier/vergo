package main

import (
	"context"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/try"
)

var (
	//go:embed demo/pay.go.txt
	demoCode string
	//go:embed demo/pay_test.go.txt
	demoTests string
)

const (
	demoModule = "module example.com/pay\n\ngo 1.24\n"
	demoBug    = "refunded+amount <= paid"
	demoFix    = "refunded <= paid && amount <= paid-refunded"
)

type demoReport struct {
	Dir string `json:"dir,omitempty"`
	// Broken is the failing input that Vergo found, as a call.
	Broken string `json:"broken"`
	// Fixed is the rule's result after the fix: passed when Lean is not
	// installed, and proved otherwise.
	Fixed string `json:"fixed"`
}

// demoModuleCommand runs the everyday commands on a small module with a bug.
// It shows what they really report, so that it cannot drift from them.
func demoModuleCommand(args []string) (result any, human string, err error) {
	f := flag.NewFlagSet("demo", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	dir := f.String("dir", "", "create the module here and keep it")
	if err := f.Parse(args); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if f.NArg() != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["demo"]))
	}
	root := *dir
	if root == "" {
		if root, err = os.MkdirTemp("", "vergo-demo-*"); err != nil {
			return nil, "", err
		}
		defer os.RemoveAll(root)
	} else {
		if err := os.MkdirAll(filepath.Dir(root), 0755); err != nil {
			return nil, "", moduleError("demo_failed", err)
		}
		// Mkdir fails if the directory exists, so nothing is overwritten.
		if err := os.Mkdir(root, 0755); err != nil {
			return nil, "", moduleError("demo_failed", fmt.Errorf("-dir needs a new directory: %w", err))
		}
	}
	if root, err = filepath.EvalSymlinks(root); err != nil {
		return nil, "", err
	}
	if root, err = filepath.Abs(root); err != nil {
		return nil, "", err
	}
	// The demo has no dependencies and must not join the user's workspace.
	for _, key := range []string{"GOWORK", "GOFLAGS"} {
		old, set := os.LookupEnv(key)
		defer func() {
			if set {
				err = errors.Join(err, os.Setenv(key, old))
			} else {
				err = errors.Join(err, os.Unsetenv(key))
			}
		}()
	}
	if err := errors.Join(os.Setenv("GOWORK", "off"), os.Setenv("GOFLAGS", "")); err != nil {
		return nil, "", err
	}
	for name, source := range map[string]string{"go.mod": demoModule, "pay.go": demoCode, "pay_test.go": demoTests} {
		if err := os.WriteFile(filepath.Join(root, name), []byte(source), 0644); err != nil {
			return nil, "", err
		}
	}

	var out strings.Builder
	say := func(format string, args ...any) { fmt.Fprintf(&out, format+"\n", args...) }
	test := func() error {
		cmd := exec.Command("go", "test", ".")
		cmd.Dir = root
		if b, err := cmd.CombinedOutput(); err != nil {
			return moduleError("demo_failed", fmt.Errorf("go test: %w\n%s", err, b))
		}
		return nil
	}
	tryRule := func() (try.Result, error) {
		found, constants, err := core.FindRules(root, nil)
		if err != nil {
			return try.Result{}, moduleError("demo_failed", err)
		}
		if len(found.Rules) != 1 {
			return try.Result{}, moduleError("demo_failed", errors.New("the demo rule is missing"))
		}
		results, err := try.Run(context.Background(), root, found.Rules, constants[found.Rules[0].Tested], try.Options{Tries: 10000, Seed: 42, Budget: 5 * time.Second})
		if err != nil {
			return try.Result{}, moduleError("demo_failed", err)
		}
		return results[0], nil
	}

	report := demoReport{Dir: *dir}
	if err := test(); err != nil {
		return nil, "", err
	}
	say("1. This function decides whether a refund is allowed. Its tests pass.\n")
	say("%s", indentGo(demoCode, "func CanRefund"))
	say("   $ go test\n   ok\n")
	say("2. A rule is a Go function that must be true for every input. This one says\n   that a refund never exceeds what is left.\n")
	say("%s", indentGo(demoTests, "func RuleCanRefund"))
	broken, err := tryRule()
	if err != nil {
		return nil, "", err
	}
	if broken.Status != try.Broken {
		return nil, "", moduleError("demo_failed", fmt.Errorf("expected a failing input, got %s", broken.Status))
	}
	report.Broken = broken.Call()
	say("3. Vergo looks for an input that breaks the rule. It needs only Go for this.\n")
	say("   $ vergo try\n   broken  %s", report.Broken)
	for _, in := range broken.Failure.Inputs {
		if name := extremeValue(in.Value); name != "" {
			say("           %s is %s", in.Name, name)
		}
	}
	say("\n   refunded+amount is too big for a uint64 and wraps around to a small number,\n   so the function allows an enormous refund.\n")

	if err := os.WriteFile(filepath.Join(root, "pay.go"), []byte(strings.Replace(demoCode, demoBug, demoFix, 1)), 0644); err != nil {
		return nil, "", err
	}
	if err := test(); err != nil {
		return nil, "", err
	}
	say("4. The fix compares without adding.\n\n   return %s\n", demoFix)
	if _, _, leanErr := leanIdentity(); leanErr == nil {
		result, _, err := verifyRules(root, []string{"."})
		if err != nil {
			return nil, "", moduleError("demo_failed", err)
		}
		report.Fixed = result.(provedReport).Rules[0].Status
		say("   $ vergo verify .\n   proved  RuleCanRefund\n")
		say("   Proved means the rule holds for every input, not only the ones a test tries.")
	} else {
		fixed, err := tryRule()
		if err != nil {
			return nil, "", err
		}
		if fixed.Status != try.Passed {
			return nil, "", moduleError("demo_failed", fmt.Errorf("the fixed rule is %s", fixed.Status))
		}
		report.Fixed = fixed.Status
		say("   $ vergo try\n   passed  RuleCanRefund (%d inputs)\n", fixed.Tried)
		say("   With Lean 4.22.0, vergo verify can prove it for every input. To install Lean,\n   run vergo setup.")
	}
	say("\nIn your own module, write a RuleXxx function in a _test.go file and run vergo try.")
	if *dir == "" {
		say("To keep this example and change it, run vergo demo -dir DIR.")
	} else {
		if err := os.WriteFile(filepath.Join(root, "pay.go"), []byte(demoCode), 0644); err != nil {
			return nil, "", err
		}
		say("The example is in %s, with the bug still in it.", *dir)
	}
	return report, out.String(), nil
}

// indentGo returns the function that starts with prefix, for display.
func indentGo(source, prefix string) string {
	source = source[strings.Index(source, prefix):]
	source = source[:strings.Index(source, "\n}\n")+3]
	return "   " + strings.ReplaceAll(strings.ReplaceAll(strings.TrimSpace(source), "\t", "    "), "\n", "\n   ") + "\n"
}
