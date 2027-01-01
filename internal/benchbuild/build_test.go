package benchbuild

import (
	"errors"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"testing"
)

func TestVersion(t *testing.T) {
	parent := t.TempDir()
	write := func(name, s string) {
		t.Helper()
		if err := os.MkdirAll(filepath.Dir(name), 0755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(name, []byte(s), 0644); err != nil {
			t.Fatal(err)
		}
	}
	conflict := filepath.Join(parent, "go.work")
	write(conflict, "go 1.26\nuse ./missing\n")
	t.Setenv("GOWORK", conflict)
	t.Setenv("GOPROXY", "off")
	repo := filepath.Join(parent, "repo")
	write(filepath.Join(repo, "go.mod"), "module example.org/vergo\ngo 1.26\n")
	t.Chdir(repo)
	git := func(t *testing.T, args ...string) string {
		t.Helper()
		out, err := exec.Command("git", args...).CombinedOutput()
		if err != nil {
			t.Fatalf("git %v: %v\n%s", args, err, out)
		}
		return string(out)
	}
	git(t, "init", "-q")
	commit := func(name string) {
		git(t, "add", ".")
		git(t, "-c", "user.name=Test", "-c", "user.email=test@example.org", "commit", "-qm", name)
		git(t, "tag", name)
	}
	const main = "cmd/vergo/main.go"
	write(main, "package main\nfunc main() {}\n")
	commit("standalone")
	write("go.work", "go 1.26\nuse (\n.\n./pkg\n)\n")
	write("pkg/go.mod", "module example.org/lib\ngo 1.26\n")
	write("pkg/lib.go", "package lib\n")
	write(main, "package main\nimport _ \"example.org/lib\"\nfunc main() {}\n")
	commit("workspace")
	write(main, "package main\nfunc main(){ missing() }\n")
	commit("broken")
	before := git(t, "worktree", "list", "--porcelain")
	dir := filepath.Join(parent, "source")
	for _, tag := range []string{"standalone", "workspace", "broken"} {
		t.Run(tag, func(t *testing.T) {
			output := filepath.Join(parent, tag)
			err := Version(tag, dir, output)
			if tag == "broken" {
				if err == nil || !strings.Contains(err.Error(), "undefined: missing") {
					t.Errorf("build error: %v", err)
				}
			} else if err != nil {
				t.Error(err)
			} else if _, err := os.Stat(output); err != nil {
				t.Error(err)
			}
			if _, err := os.Stat(dir); !errors.Is(err, os.ErrNotExist) {
				t.Errorf("worktree directory remains: %v", err)
			}
			if after := git(t, "worktree", "list", "--porcelain"); after != before {
				t.Errorf("worktrees changed: %s", after)
			}
			if os.Getenv("GOWORK") != conflict {
				t.Error("changed parent workspace")
			}
		})
	}
}
