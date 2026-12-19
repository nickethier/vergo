package main

import (
	"fmt"
	"regexp"
	"strings"
	"unicode"
	"unicode/utf8"
)

var simpleReplayArg = regexp.MustCompile(`^[a-zA-Z0-9_./-]+$`)

// Use only the CLI's input path (or its own reduced file) and validated
// manifest selectors. Never splice trace metadata into a shell command.
func replayCommand(target, test, path string) string {
	if strings.HasPrefix(path, "-") {
		path = "./" + path
	}
	args := []string{target, test, path}
	for i, arg := range args {
		if arg == "" || !utf8.ValidString(arg) || strings.IndexFunc(arg, func(r rune) bool { return !unicode.IsPrint(r) }) >= 0 {
			return ""
		}
		if !simpleReplayArg.MatchString(arg) {
			args[i] = "'" + strings.ReplaceAll(arg, "'", "'\\''") + "'"
		}
	}
	return fmt.Sprintf("vergo replay -target %s -test %s %s", args[0], args[1], args[2])
}
