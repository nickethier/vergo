package core

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"golang.org/x/tools/go/packages"
)

type goBuildContext struct{ GOMOD, GOWORK, GOFLAGS string }

func readBuildContext(dir string, environ []string) (env goBuildContext, err error) {
	cmd := exec.Command("go", "env", "-json", "GOMOD", "GOWORK", "GOFLAGS")
	cmd.Dir, cmd.Env = dir, environ
	data, err := goCommandOutput(cmd)
	if err != nil {
		return env, fmt.Errorf("resolve the Go build context: %w", err)
	}
	return env, json.Unmarshal(data, &env)
}

// Protect the active module files against implicit Go updates. Even in
// readonly mode, go list may update the active workspace's checksum file.
func protectModuleMetadata(cfg *packages.Config) (func(), error) {
	env, err := readBuildContext(cfg.Dir, cfg.Env)
	if err != nil {
		return nil, err
	}
	var names []string
	if env.GOWORK != "" && env.GOWORK != "off" {
		if cleanup, err := copyWorkspace(cfg, env.GOWORK); cleanup != nil || err != nil {
			return cleanup, err
		}
		names = []string{env.GOWORK + ".sum"}
	} else if env.GOMOD != "" && env.GOMOD != os.DevNull {
		mod := env.GOMOD
		if alternate := goFlagValue(env.GOFLAGS, "modfile"); alternate != "" {
			mod = overlayPath(cfg.Dir, alternate)
		}
		names = []string{mod, strings.TrimSuffix(mod, ".mod") + ".sum"}
	}
	if len(names) == 0 {
		return func() {}, nil
	}
	var overlay struct{ Replace map[string]string }
	if current := goFlagValue(env.GOFLAGS, "overlay"); current != "" {
		data, err := os.ReadFile(overlayPath(cfg.Dir, current))
		if err != nil {
			return nil, fmt.Errorf("read the Go overlay: %w", err)
		}
		if err := json.Unmarshal(data, &overlay); err != nil {
			return nil, fmt.Errorf("decode the Go overlay: %w", err)
		}
	}
	if overlay.Replace == nil {
		overlay.Replace = make(map[string]string)
	}
	for _, name := range names {
		present := false
		for key := range overlay.Replace {
			if overlayPath(cfg.Dir, key) == name {
				present = true
				break
			}
		}
		if present {
			continue
		}
		if _, err := os.Stat(name); os.IsNotExist(err) {
			overlay.Replace[name] = ""
		} else if err != nil {
			return nil, err
		} else {
			overlay.Replace[name] = name
		}
	}
	file, err := os.CreateTemp("", "vergo-scan-overlay-*.json")
	if err != nil {
		return nil, err
	}
	cleanup := func() { _ = os.Remove(file.Name()) }
	encErr := json.NewEncoder(file).Encode(overlay)
	closeErr := file.Close()
	if encErr != nil || closeErr != nil {
		cleanup()
		return nil, fmt.Errorf("write the read-only Go overlay: %w", errors.Join(encErr, closeErr))
	}
	cfg.BuildFlags = append(cfg.BuildFlags, "-overlay="+file.Name())
	return cleanup, nil
}

func emptyDiscoveryError(cfg packages.Config, patterns []string) error {
	// go/packages can return an empty result when go list -e fails before
	// emitting package records. Rerun the diagnostic without -e in that case.
	args := append([]string{"list", "-deps", "-buildvcs=false"}, cfg.BuildFlags...)
	args = append(append(args, "--"), patterns...)
	cmd := exec.Command("go", args...)
	cmd.Dir, cmd.Env = cfg.Dir, cfg.Env
	if _, err := goCommandOutput(cmd); err != nil {
		return err
	}
	return errors.New("no Go packages match the selected patterns")
}

func goCommandOutput(cmd *exec.Cmd) ([]byte, error) {
	data, err := cmd.Output()
	if e, ok := err.(*exec.ExitError); ok && len(e.Stderr) != 0 {
		return nil, errors.New(strings.TrimSpace(string(e.Stderr)))
	}
	return data, err
}

func overlayPath(dir, name string) string {
	if filepath.IsAbs(name) {
		return filepath.Clean(name)
	}
	return filepath.Join(dir, name)
}

func goFlagValue(flags, name string) string {
	var value string
	const whitespace = " \t\r\n"
	for {
		flags = strings.TrimLeft(flags, whitespace)
		if flags == "" {
			return value
		}
		// GOFLAGS permits quotes around a whole flag, without escapes.
		var flag string
		if flags[0] == '\'' || flags[0] == '"' {
			flag, flags, _ = strings.Cut(flags[1:], flags[:1])
		} else if i := strings.IndexAny(flags, whitespace); i >= 0 {
			flag, flags = flags[:i], flags[i:]
		} else {
			flag, flags = flags, ""
		}
		key, arg, found := strings.Cut(strings.TrimLeft(flag, "-"), "=")
		if found && key == name {
			value = arg
		}
	}
}
