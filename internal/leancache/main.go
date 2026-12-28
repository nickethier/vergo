//go:build linux

// Command leancache runs Lean and remembers the results, so that CI does not
// check the same Lean modules again.
//
// Command citest installs it as "lean" in front of the real one. It uses three
// directories in VERGO_LEANCACHE_DIR:
//
//   - main has the results of the last run on the main branch, for a pull request,
//   - earlier has the results of an earlier run on the same pull request or on main, and
//   - new receives the results of this run that are not in main.
//
// A result is found by a digest of everything Lean reads: its version, the
// arguments, the source and every compiled module that the source can import.
// A change to Vergo that alters any of them runs Lean. Every test still runs
// and compares what Lean said with what it expects.
//
// This is for CI only. Whoever can write to these directories decides what the
// tests see.
package main

import (
	"bytes"
	"crypto/sha256"
	"encoding/gob"
	"errors"
	"fmt"
	"io/fs"
	"os"
	"os/exec"
	"path/filepath"
	"runtime"
	"strings"
	"syscall"
	"time"
)

// result is what one Lean process did.
type result struct {
	Exit           int
	Stdout, Stderr []byte
	// Olean is the compiled module, if the arguments ask for one.
	Olean []byte
}

func main() {
	// Linux stops the child when the thread that started it ends.
	runtime.LockOSThread()
	real := os.Getenv("VERGO_LEANCACHE_LEAN")
	if real == "" {
		fmt.Fprintln(os.Stderr, "leancache: VERGO_LEANCACHE_LEAN is not set")
		os.Exit(1)
	}
	args := os.Args[1:]
	source, olean, ok := compilation(args)
	dir := os.Getenv("VERGO_LEANCACHE_DIR")
	if !ok || dir == "" || os.Getenv("LEAN_PATH") != "." {
		passThrough(real, args)
	}
	start := time.Now()
	key, err := digest(args, source)
	if err != nil {
		passThrough(real, args)
	}
	if r, ok := load(dir, key); ok && replay(r, olean) {
		note(dir, "reused", start)
		os.Exit(r.Exit)
	}
	r, ok := run(real, args, olean)
	if ok {
		// The cache only saves time, so a full disk is no error.
		_ = store(dir, key, r)
	}
	note(dir, "checked", start)
	os.Exit(r.Exit)
}

// passThrough becomes the real Lean.
func passThrough(real string, args []string) {
	err := syscall.Exec(real, append([]string{real}, args...), os.Environ())
	fmt.Fprintln(os.Stderr, "leancache:", err)
	os.Exit(1)
}

// compilation recognizes the calls that check one source file and depend on
// nothing but files in the working directory. Everything else, such as running
// a program, is not remembered.
func compilation(args []string) (source, olean string, ok bool) {
	for i := 0; i < len(args); i++ {
		switch a := args[i]; {
		case strings.HasPrefix(a, "-D"):
		case a == "-o" && i+1 < len(args) && olean == "":
			i++
			olean = args[i]
			if !filepath.IsLocal(olean) {
				return "", "", false
			}
		case strings.HasSuffix(a, ".lean") && filepath.IsLocal(a) && source == "":
			source = a
		default:
			return "", "", false
		}
	}
	return source, olean, source != ""
}

// digest covers the inputs of a compilation in the working directory. It does
// not work out which modules the source imports, and takes all of them.
func digest(args []string, source string) (string, error) {
	h := sha256.New()
	write := func(b []byte) { fmt.Fprintf(h, "%d:", len(b)); h.Write(b) }
	write([]byte(os.Getenv("VERGO_LEANCACHE_VERSION")))
	for _, a := range args {
		write([]byte(a))
	}
	text, err := os.ReadFile(source)
	if err != nil {
		return "", err
	}
	write(text)
	err = filepath.WalkDir(".", func(path string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() || filepath.Ext(path) != ".olean" {
			return err
		}
		data, err := os.ReadFile(path)
		write([]byte(path))
		write(data)
		return err
	})
	return fmt.Sprintf("%x", h.Sum(nil)), err
}

// load finds a result, and keeps it for the next run unless main has it.
func load(dir, key string) (result, bool) {
	for _, from := range []string{"main", "new", "earlier"} {
		r, err := read(filepath.Join(dir, from, key))
		if err != nil {
			continue
		}
		if from == "earlier" {
			_ = store(dir, key, r)
		}
		return r, true
	}
	return result{}, false
}

// read checks the digest at the start of a file, in case it is damaged.
func read(name string) (r result, err error) {
	data, err := os.ReadFile(name)
	if err != nil {
		return r, err
	}
	if len(data) < sha256.Size {
		return r, errors.New("short file")
	}
	if sum := sha256.Sum256(data[sha256.Size:]); !bytes.Equal(sum[:], data[:sha256.Size]) {
		return r, errors.New("damaged file")
	}
	return r, gob.NewDecoder(bytes.NewReader(data[sha256.Size:])).Decode(&r)
}

func store(dir, key string, r result) error {
	dir = filepath.Join(dir, "new")
	var data bytes.Buffer
	if err := gob.NewEncoder(&data).Encode(r); err != nil {
		return err
	}
	if err := os.MkdirAll(dir, 0o700); err != nil {
		return err
	}
	f, err := os.CreateTemp(dir, "new-*")
	if err != nil {
		return err
	}
	sum := sha256.Sum256(data.Bytes())
	_, err = f.Write(append(sum[:], data.Bytes()...))
	if err = errors.Join(err, f.Close()); err == nil {
		err = os.Rename(f.Name(), filepath.Join(dir, key))
	}
	if err != nil {
		os.Remove(f.Name())
	}
	return err
}

func replay(r result, olean string) bool {
	if olean != "" && r.Exit == 0 && os.WriteFile(olean, r.Olean, 0o600) != nil {
		return false
	}
	os.Stdout.Write(r.Stdout)
	os.Stderr.Write(r.Stderr)
	return true
}

// run reports false when the result must not be remembered.
func run(real string, args []string, olean string) (result, bool) {
	cmd := exec.Command(real, args...)
	cmd.Stdin = os.Stdin
	// Tests stop Lean at a time limit by killing this process.
	cmd.SysProcAttr = &syscall.SysProcAttr{Pdeathsig: syscall.SIGKILL}
	var stdout, stderr bytes.Buffer
	cmd.Stdout, cmd.Stderr = &stdout, &stderr
	err := cmd.Run()
	r := result{Stdout: stdout.Bytes(), Stderr: stderr.Bytes()}
	os.Stdout.Write(r.Stdout)
	os.Stderr.Write(r.Stderr)
	var exit *exec.ExitError
	switch {
	case errors.As(err, &exit):
		r.Exit = exit.ExitCode()
	case err != nil:
		fmt.Fprintln(os.Stderr, "leancache:", err)
		r.Exit = -1
	}
	if olean != "" && r.Exit == 0 {
		if r.Olean, err = os.ReadFile(olean); err != nil {
			return r, false
		}
	}
	// Any other exit status is a crash, which may not happen again.
	return r, r.Exit == 0 || r.Exit == 1
}

// note adds a line about a call to the file log, which citest sums up.
func note(dir, outcome string, start time.Time) {
	f, err := os.OpenFile(filepath.Join(dir, "log"), os.O_APPEND|os.O_CREATE|os.O_WRONLY, 0o600)
	if err == nil {
		fmt.Fprintf(f, "%s %.2f\n", outcome, time.Since(start).Seconds())
		f.Close()
	}
}
