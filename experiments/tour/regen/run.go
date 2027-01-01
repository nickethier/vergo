package main

import (
	"bytes"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

func repoRoot() (string, error) {
	wd, err := os.Getwd()
	if err != nil {
		return "", err
	}
	dir := wd
	for {
		if _, err := os.Stat(filepath.Join(dir, "go.mod")); err == nil {
			if _, err := os.Stat(filepath.Join(dir, "cmd/vergo")); err == nil {
				return dir, nil
			}
		}
		parent := filepath.Dir(dir)
		if parent == dir {
			return "", fmt.Errorf("vergo repo root not found from %s", wd)
		}
		dir = parent
	}
}

func (g *gen) lookPath() {
	home, _ := os.UserHomeDir()
	extra := []string{
		filepath.Join(home, ".vergo/lean-4.22.0/bin"),
		filepath.Join(home, ".vergo/quint-0.35.0/bin"),
	}
	os.Setenv("PATH", strings.Join(extra, ":")+":"+os.Getenv("PATH"))
	os.Unsetenv("VERGO_QUINT_BIN")
}

func runCmd(dir string, env []string, name string, args ...string) (stdout, stderr string, exit int, err error) {
	cmd := exec.Command(name, args...)
	cmd.Dir = dir
	cmd.Env = append(os.Environ(), env...)
	var out, errb bytes.Buffer
	cmd.Stdout = &out
	cmd.Stderr = &errb
	runErr := cmd.Run()
	exit = 0
	if runErr != nil {
		if ee, ok := runErr.(*exec.ExitError); ok {
			exit = ee.ExitCode()
		} else {
			return out.String(), errb.String(), -1, runErr
		}
	}
	return out.String(), errb.String(), exit, nil
}

func (g *gen) vergoCmd(dir string, args ...string) (Run, error) {
	env := []string{}
	if dir != g.root {
		env = append(env, "GOWORK=off")
	} else {
		env = append(env, "GOWORK=")
	}
	stdout, stderr, exit, err := runCmd(dir, env, g.vergo, args...)
	if err != nil {
		return Run{}, err
	}
	return Run{
		Command:  strings.Join(append([]string{filepath.Base(g.vergo)}, args...), " "),
		Platform: g.platform,
		Exit:     exit,
		Stdout:   stdout,
		Stderr:   stderr,
	}, nil
}

func copyTree(src, dst string) error {
	return filepath.Walk(src, func(path string, info os.FileInfo, err error) error {
		if err != nil {
			return err
		}
		rel, err := filepath.Rel(src, path)
		if err != nil {
			return err
		}
		target := filepath.Join(dst, rel)
		if info.IsDir() {
			return os.MkdirAll(target, 0o755)
		}
		b, err := os.ReadFile(path)
		if err != nil {
			return err
		}
		return writeFile(target, b)
	})
}

func gitArchive(root, commit, dst string) error {
	if err := os.MkdirAll(dst, 0o755); err != nil {
		return err
	}
	cmd := exec.Command("git", "-C", root, "archive", "--format=tar", commit)
	var buf bytes.Buffer
	cmd.Stdout = &buf
	cmd.Stderr = os.Stderr
	if err := cmd.Run(); err != nil {
		return fmt.Errorf("git archive: %w", err)
	}
	tar := exec.Command("tar", "-xf", "-", "-C", dst)
	tar.Stdin = &buf
	tar.Stderr = os.Stderr
	return tar.Run()
}
