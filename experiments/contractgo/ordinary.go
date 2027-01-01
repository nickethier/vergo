package main

import (
	"fmt"
	"go/scanner"
	"go/token"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

// The Go scanner consumes complete comments and literal tokens. Only a bare
// @ can start an extension. Leave all ordinary diagnostics to cmd/compile.
func hasAt(data []byte) bool {
	var s scanner.Scanner
	f := token.NewFileSet().AddFile("", -1, len(data))
	s.Init(f, data, func(token.Position, string) {}, 0)
	for {
		_, t, l := s.Scan()
		if t == token.EOF {
			return false
		}
		if t == token.ILLEGAL && l == "@" {
			return true
		}
	}
}

// Go -toolexec compatibility probe. Deliberately refuses dialect inputs:
// the standalone verifier is single-file and cannot check a package build.
func tool(args []string) {
	if filepath.Base(args[0]) == "compile" {
		count := 0
		for _, a := range args[1:] {
			if strings.HasSuffix(a, ".go") && !strings.HasPrefix(a, "-") {
				b, err := os.ReadFile(a)
				check(err)
				if hasAt(b) {
					stop("extension in ordinary corpus", a)
				}
				count++
			}
		}
		if count > 0 {
			f, err := os.OpenFile(os.Getenv("CONTRACTGO_LOG"), os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0600)
			check(err)
			_, err = fmt.Fprintln(f, os.Getenv("TOOLEXEC_IMPORTPATH"), count)
			check(err)
			check(f.Close())
		}
	}
	c := exec.Command(args[0], args[1:]...)
	c.Stdout = os.Stdout
	c.Stderr = os.Stderr
	c.Stdin = os.Stdin
	if err := c.Run(); err != nil {
		if e, ok := err.(*exec.ExitError); ok {
			os.Exit(e.ExitCode())
		}
		stop(err)
	}
}
