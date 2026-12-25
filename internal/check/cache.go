package check

import (
	"bytes"
	"crypto/sha256"
	"errors"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"time"
)

// cacheAge is how long a library stays in the cache after its last use.
const cacheAge = 30 * 24 * time.Hour

// CompileCached is Compile for Vergo's own libraries, which are the same in
// every run. It keeps the result in the user's cache directory, under a name
// that depends on the source, the imports and the Lean release. It compiles
// again when the cache cannot be used.
//
// Lean does not check a compiled module again, so whoever can write to that
// directory can make Vergo accept a wrong proof. The same is true for the
// directory that Vergo installs Lean in, and for Go's build cache.
func CompileCached(m Module, imports ...Compiled) (Compiled, error) {
	path, err := modulePath(m.Name)
	if err != nil {
		return Compiled{}, err
	}
	dir, err := os.UserCacheDir()
	if err != nil {
		return Compile(m, imports...)
	}
	version, err := leanVersion()
	if err != nil {
		return Compiled{}, err
	}
	key := sha256.New()
	write := func(b []byte) { fmt.Fprintf(key, "%d:%s\n", len(b), b) }
	write([]byte(version))
	write([]byte(m.Name))
	write([]byte(m.Source))
	var c Compiled
	for _, i := range imports {
		for _, f := range i.files {
			write([]byte(f.path))
			write(f.olean)
		}
		c.files = append(c.files, i.files...)
	}
	dir = filepath.Join(dir, "vergo", "lean")
	file := filepath.Join(dir, fmt.Sprintf("%s-%x.olean", m.Name, key.Sum(nil)))
	if olean, err := readCached(file); err == nil {
		c.files = append(c.files, compiledFile{path, olean})
		return c, nil
	}
	built, err := Compile(m, imports...)
	if err != nil {
		return built, err
	}
	// The cache only saves time, so a full or read-only disk is no error.
	_ = writeCached(file, built.files[len(built.files)-1].olean)
	pruneCache(dir, time.Now().Add(-cacheAge))
	return built, nil
}

// leanVersion leaves out what elan prints when it installs Lean first.
func leanVersion() (string, error) {
	p, err := newProject()
	if err != nil {
		return "", err
	}
	defer p.close()
	version, err := p.version()
	for line := range strings.Lines(version) {
		if strings.HasPrefix(line, "Lean (version ") {
			return strings.TrimSpace(line), err
		}
	}
	return version, err
}

// A cached file starts with the digest of the rest, because Lean could crash or
// worse on a damaged module.
func readCached(file string) ([]byte, error) {
	data, err := os.ReadFile(file)
	if err != nil {
		return nil, err
	}
	if len(data) < sha256.Size {
		return nil, errors.New("short file")
	}
	olean := data[sha256.Size:]
	if sum := sha256.Sum256(olean); !bytes.Equal(sum[:], data[:sha256.Size]) {
		return nil, errors.New("damaged file")
	}
	now := time.Now()
	_ = os.Chtimes(file, now, now)
	return olean, nil
}

func writeCached(file string, olean []byte) error {
	if err := os.MkdirAll(filepath.Dir(file), 0700); err != nil {
		return err
	}
	f, err := os.CreateTemp(filepath.Dir(file), "new-*.tmp")
	if err != nil {
		return err
	}
	sum := sha256.Sum256(olean)
	_, err = f.Write(append(sum[:], olean...))
	if err = errors.Join(err, f.Close()); err == nil {
		// Another run may have written the same file, which is just as good.
		err = os.Rename(f.Name(), file)
	}
	if err != nil {
		os.Remove(f.Name())
	}
	return err
}

// pruneCache removes libraries of other Vergo versions, and unfinished files.
func pruneCache(dir string, before time.Time) {
	entries, err := os.ReadDir(dir)
	if err != nil {
		return
	}
	for _, e := range entries {
		if !strings.HasSuffix(e.Name(), ".olean") && !strings.HasSuffix(e.Name(), ".tmp") {
			continue
		}
		if info, err := e.Info(); err == nil && info.Mode().IsRegular() && info.ModTime().Before(before) {
			os.Remove(filepath.Join(dir, e.Name()))
		}
	}
}
