package core

import (
	"errors"
	"os"
	"path/filepath"
	"slices"
	"strings"

	"golang.org/x/mod/modfile"
	"golang.org/x/tools/go/packages"
)

// Workspace returns the directory of the go.work file that is active in dir
// and the directories of its modules. The first result is empty without one.
func Workspace(dir string) (string, []string, error) {
	env, err := readBuildContext(dir, nil)
	if err != nil || env.GOWORK == "" || env.GOWORK == "off" {
		return "", nil, err
	}
	work, err := readWorkspace(env.GOWORK)
	if err != nil {
		return "", nil, err
	}
	return filepath.Dir(env.GOWORK), workspaceModules(work), nil
}

// readWorkspace parses a go.work file and makes its local paths absolute.
func readWorkspace(name string) (*modfile.WorkFile, error) {
	data, err := os.ReadFile(name)
	if err != nil {
		return nil, err
	}
	work, err := modfile.ParseWork(name, data, nil)
	if err != nil {
		return nil, err
	}
	absolute := func(path string) string {
		return filepath.ToSlash(overlayPath(filepath.Dir(name), filepath.FromSlash(path)))
	}
	for _, use := range slices.Clone(work.Use) {
		path := use.Path
		if filepath.IsAbs(filepath.FromSlash(path)) {
			continue
		}
		if err := errors.Join(work.DropUse(path), work.AddUse(absolute(path), "")); err != nil {
			return nil, err
		}
	}
	for _, r := range slices.Clone(work.Replace) {
		if r.New.Version != "" || filepath.IsAbs(filepath.FromSlash(r.New.Path)) {
			continue
		}
		if err := work.AddReplace(r.Old.Path, r.Old.Version, absolute(r.New.Path), ""); err != nil {
			return nil, err
		}
	}
	work.Cleanup()
	return work, nil
}

func workspaceModules(work *modfile.WorkFile) []string {
	var dirs []string
	for _, use := range work.Use {
		dirs = append(dirs, filepath.Clean(filepath.FromSlash(use.Path)))
	}
	slices.Sort(dirs)
	return dirs
}

// copyWorkspace points cfg at a temporary copy of a go.work file. Go often has
// checksums to add for a workspace and refuses to go on if it cannot, so they
// go to the copy's go.work.sum. It returns a nil cleanup if there is nothing
// that Go would write, or if Go should report what is wrong with the file.
func copyWorkspace(cfg *packages.Config, name string) (cleanup func(), err error) {
	if _, err := os.Stat(filepath.Join(filepath.Dir(name), "vendor", "modules.txt")); err == nil {
		return nil, nil // Go looks for vendor next to go.work, and needs no checksums.
	}
	work, err := readWorkspace(name)
	if err != nil {
		return nil, nil
	}
	dir, err := os.MkdirTemp("", "vergo-workspace-*")
	if err != nil {
		return nil, err
	}
	cleanup = func() { _ = os.RemoveAll(dir) }
	copied := filepath.Join(dir, "go.work")
	err = os.WriteFile(copied, modfile.Format(work.Syntax), 0600)
	sums, sumErr := os.ReadFile(name + ".sum")
	if sumErr == nil {
		sumErr = os.WriteFile(copied+".sum", sums, 0600)
	} else if errors.Is(sumErr, os.ErrNotExist) {
		sumErr = nil
	}
	if err := errors.Join(err, sumErr); err != nil {
		cleanup()
		return nil, err
	}
	cfg.Env = append(slices.Clone(cfg.Env), "GOWORK="+copied)
	return cleanup, nil
}

// workspacePatterns lets ./... in a directory above the modules of a workspace
// select all of them. Go itself accepts it only inside a module.
func workspacePatterns(cfg packages.Config, patterns []string) []string {
	if !slices.ContainsFunc(patterns, func(p string) bool { return strings.HasSuffix(p, "/...") }) {
		return patterns
	}
	env, err := readBuildContext(cfg.Dir, cfg.Env)
	if err != nil || env.GOWORK == "" || env.GOWORK == "off" {
		return patterns
	}
	work, err := readWorkspace(env.GOWORK)
	if err != nil {
		return patterns
	}
	modules := workspaceModules(work)
	var result []string
	for _, p := range patterns {
		base, ok := strings.CutSuffix(p, "/...")
		if !ok || base != "." && base != ".." && !strings.HasPrefix(base, "./") && !strings.HasPrefix(base, "../") {
			result = append(result, p)
			continue
		}
		base = filepath.Join(cfg.Dir, filepath.FromSlash(base))
		var below []string
		for _, m := range modules {
			if rel, err := filepath.Rel(m, base); err == nil && filepath.IsLocal(rel) {
				below = nil // base is inside this module
				break
			}
			if rel, err := filepath.Rel(base, m); err == nil && filepath.IsLocal(rel) {
				if rel, err = filepath.Rel(cfg.Dir, m); err == nil {
					below = append(below, "./"+filepath.ToSlash(rel)+"/...")
				}
			}
		}
		if len(below) == 0 {
			below = []string{p}
		}
		result = append(result, below...)
	}
	return result
}
