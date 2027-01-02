package check

import (
	"bytes"
	"context"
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
// every run. It keeps the result in the user's cache directory, for Cached.
func CompileCached(ctx context.Context, m Module, imports ...Compiled) (Compiled, error) {
	start := time.Now()
	built, err := compile(ctx, m, imports...)
	elapsed := time.Since(start)
	if err != nil {
		return built, err
	}
	// The cache only saves time, so a full or read-only disk is no error.
	if file, _, err := cacheFile(m, imports); err == nil && file != "" {
		saved := writeCached(file, built.files[len(built.files)-1].olean) == nil
		if os.Getenv("VERGO_LIBRARY_TRACE") == "1" {
			fmt.Fprintf(os.Stderr, "vergo library key=%s compile_ns=%d saved=%t\n", filepath.Base(file), elapsed.Nanoseconds(), saved)
		}
		pruneCache(filepath.Dir(file), time.Now().Add(-cacheAge))
	}
	return built, nil
}

// Cached returns what CompileCached has kept of m, if it has.
//
// Lean does not check a compiled module again, so whoever can write to that
// directory can make Vergo accept a wrong proof. The same is true for the
// directory that Vergo installs Lean in, and for Go's build cache.
func Cached(m Module, imports ...Compiled) (c Compiled, kept bool, err error) {
	file, path, err := cacheFile(m, imports)
	if err != nil || file == "" {
		return Compiled{}, false, err
	}
	olean, err := readCached(file)
	if os.Getenv("VERGO_LIBRARY_TRACE") == "1" {
		fmt.Fprintf(os.Stderr, "vergo library key=%s hit=%t\n", filepath.Base(file), err == nil)
	}
	if err != nil {
		return Compiled{}, false, nil
	}
	return merge(imports).With(Compiled{files: []compiledFile{{path, olean}}}), true, nil
}

// CacheDir is where CompileCached keeps its results.
func CacheDir() (string, error) {
	dir, err := os.UserCacheDir()
	return filepath.Join(dir, "vergo", "lean"), err
}

// cacheFile names the file for a module, which depends on its source, its
// imports and the Lean release. The name is empty if there is no cache.
func cacheFile(m Module, imports []Compiled) (file, path string, err error) {
	if path, err = modulePath(m.Name); err != nil {
		return "", "", err
	}
	dir, err := CacheDir()
	if err != nil {
		return "", path, nil
	}
	version, err := leanVersion()
	if err != nil {
		return "", "", err
	}
	return filepath.Join(dir, cacheName(m, imports, version)), path, nil
}

func cacheName(m Module, imports []Compiled, version string) string {
	key := sha256.New()
	write := func(b []byte) { fmt.Fprintf(key, "%d:%s\n", len(b), b) }
	write([]byte(version))
	write([]byte(m.Name))
	write([]byte(m.Source))
	for _, f := range merge(imports).files {
		write([]byte(f.path))
		write(f.olean)
	}
	return fmt.Sprintf("%s-%x.olean", m.Name, key.Sum(nil))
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
