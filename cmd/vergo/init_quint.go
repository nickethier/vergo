package main

import (
	"embed"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"

	"github.com/nickethier/vergo/internal/manifest"
)

//go:embed init_quint/*
var quintStarter embed.FS

func initQuintModule(root string, args []string) (any, string, error) {
	if len(args) != 0 {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["init-quint"]))
	}
	dir, err := os.OpenRoot(root)
	if err != nil {
		return nil, "", err
	}
	defer dir.Close()
	// Never merge generated code into an existing package. Check both names
	// before writing and still require exclusive creation on every write.
	const pkg = "quintstarter"
	for _, name := range []string{manifest.Filename, pkg} {
		if _, err := dir.Lstat(name); err == nil {
			return nil, "", moduleError("already_initialized", fmt.Errorf("%s exists; run init-quint in a fresh Go module", name))
		} else if !errors.Is(err, os.ErrNotExist) {
			return nil, "", err
		}
	}
	if err := dir.Mkdir(pkg, 0755); err != nil {
		return nil, "", err
	}
	if err := dir.Mkdir(filepath.Join(pkg, "regressions"), 0755); err != nil {
		return nil, "", err
	}
	var files []string
	for _, name := range []string{"deadline.qnt", "request.go.txt", "request_test.go.txt", "README.md", "regressions/README.md", manifest.Filename} {
		data, err := quintStarter.ReadFile("init_quint/" + name)
		if err != nil {
			return nil, "", err
		}
		path := name
		if name != manifest.Filename {
			path = pkg + "/" + strings.TrimSuffix(name, ".txt")
		}
		f, err := dir.OpenFile(filepath.FromSlash(path), os.O_CREATE|os.O_EXCL|os.O_WRONLY, 0644)
		if err != nil {
			return nil, "", err
		}
		_, err = f.Write(data)
		if err = errors.Join(err, f.Close()); err != nil {
			return nil, "", err
		}
		files = append(files, path)
	}
	const next = "Follow quintstarter/README.md to link the matching Vergo version and run vergo verify. Expect deadline-go to fail on the seeded bug."
	return map[string]any{"files": files, "next": next}, "Created vergo.yaml and quintstarter/. " + next, nil
}
