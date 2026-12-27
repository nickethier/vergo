package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"path"
	"path/filepath"
	"runtime/debug"
	"strings"

	"github.com/nickethier/vergo/specs"
)

const modelAddUsage = `vergo model add [NAME...] [-dir DIR]
Copies ready-made parts for a Quint model into DIR, which is the current directory by default. Put them beside your model and import them there. Nothing existing is overwritten.
Without a name, it lists the parts.`

// addModelParts copies modules of package specs beside the user's model.
func addModelParts(args []string, w io.Writer) error {
	f := flag.NewFlagSet("model add", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	dir := f.String("dir", ".", "directory of the model")
	var parts []specs.Block
	// Flags may come before or after the names.
	for len(args) > 0 {
		if err := f.Parse(args); err != nil {
			return fmt.Errorf("%w\n\n%s", err, modelAddUsage)
		}
		if args = f.Args(); len(args) == 0 {
			break
		}
		part, ok := specs.Find(strings.TrimSuffix(args[0], ".qnt"))
		if !ok {
			return fmt.Errorf("there is no part named %s\n\n%s", args[0], partList())
		}
		parts, args = append(parts, part), args[1:]
	}
	if len(parts) == 0 {
		_, err := fmt.Fprintln(w, partList())
		return err
	}
	if info, err := os.Stat(*dir); err != nil || !info.IsDir() {
		return fmt.Errorf("-dir %s is not a directory", *dir)
	}

	// Check every file before writing the first.
	have := map[string]bool{}
	for _, part := range parts {
		name := filepath.Join(*dir, part.File())
		old, err := os.ReadFile(name)
		if errors.Is(err, fs.ErrNotExist) {
			continue
		}
		if err != nil {
			return err
		}
		if !bytes.HasSuffix(old, part.Source()) {
			return fmt.Errorf("%s exists already and is different, so vergo model add wrote nothing", name)
		}
		have[part.Name] = true
	}
	for _, part := range parts {
		name := filepath.Join(*dir, part.File())
		verb := "You already have"
		if !have[part.Name] {
			header := fmt.Sprintf("// Copied from Vergo%s with vergo model add %s. You can change it.\n", copiedVersion(), part.Name)
			if err := createFile(name, append([]byte(header), part.Source()...)); err != nil {
				return err
			}
			have[part.Name] = true
			verb = "Created"
		}
		fmt.Fprintf(w, "%s %s. It models %s.\n", verb, name, part.About)
	}
	fmt.Fprint(w, "\nTo use it, add this to a model in the same directory:\n\n")
	for _, part := range parts {
		fmt.Fprintf(w, "  %s\n", part.Import())
	}
	fmt.Fprintln(w)
	for _, part := range parts {
		if part.Go != "" {
			fmt.Fprintf(w, "In the test of your code, %s.\n", part.Go)
		}
	}
	_, err := fmt.Fprintf(w, "The guide has an example: %s\n", messagesGuide)
	return err
}

const messagesGuide = "https://github.com/nickethier/vergo/blob/main/docs/quint-messages.md"

func createFile(name string, data []byte) error {
	f, err := os.OpenFile(name, os.O_WRONLY|os.O_CREATE|os.O_EXCL, 0o644)
	if err != nil {
		return err
	}
	_, err = f.Write(data)
	return errors.Join(err, f.Close())
}

func partList() string {
	var out strings.Builder
	out.WriteString("Parts for your model:\n\n")
	for _, part := range specs.Blocks {
		fmt.Fprintf(&out, "  %-10s %s\n", part.Name, part.About)
	}
	out.WriteString("\nvergo model add NAME -dir DIR copies one into the directory of your model.")
	return out.String()
}

// copiedVersion is empty for a build that has no version.
func copiedVersion() string {
	info, ok := debug.ReadBuildInfo()
	if !ok || info.Main.Version == "" || info.Main.Version == "(devel)" {
		return ""
	}
	version, _, _ := strings.Cut(info.Main.Version, "+dirty")
	return " " + version
}

// checkImports refuses a model that vergo verify could not check, because it
// imports a file that is missing or outside the Go module.
func checkImports(root, specFile string) (map[string]string, error) {
	_, files, err := specClosureFiles(root, specFile)
	var outside *outsideModule
	switch {
	case errors.As(err, &outside):
		advice := "Copy that file into your module and import the copy, so that everyone who has the module can run the check"
		if part, ok := specs.Find(strings.TrimSuffix(path.Base(outside.file), ".qnt")); ok {
			advice = fmt.Sprintf("Run vergo model add %s -dir %s, and use %s in the model", part.Name, path.Dir(specFile), part.Import())
		}
		return nil, fmt.Errorf("%w. %s", err, advice)
	case errors.Is(err, fs.ErrNotExist):
		var missing *fs.PathError
		if errors.As(err, &missing) {
			file := relativeTo(root, missing.Path)
			err = fmt.Errorf("the model imports %s, but there is no such file", file)
			if part, ok := specs.Find(strings.TrimSuffix(path.Base(file), ".qnt")); ok {
				err = fmt.Errorf("%w. Run vergo model add %s -dir %s, and use %s in the model", err, part.Name, path.Dir(specFile), part.Import())
			}
		}
		return nil, err
	}
	// Quint explains any other error better.
	return files, nil
}

func relativeTo(root, name string) string {
	if rel, err := filepath.Rel(root, name); err == nil && filepath.IsLocal(rel) {
		return filepath.ToSlash(rel)
	}
	return filepath.ToSlash(name)
}

// importedParts returns the parts of package specs that a model uses.
func importedParts(files map[string]string) []specs.Block {
	var parts []specs.Block
	for _, part := range specs.Blocks {
		for file := range files {
			if path.Base(file) == part.File() {
				parts = append(parts, part)
				break
			}
		}
	}
	return parts
}
