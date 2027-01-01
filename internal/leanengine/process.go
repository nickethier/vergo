package leanengine

import (
	"bufio"
	"context"
	"crypto/sha256"
	_ "embed"
	"encoding/binary"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"

	"github.com/nickethier/vergo/internal/lean"
)

//go:embed Worker.lean
var source []byte

const build = "ba2cbbf09d4978f416e0ebd1fceeebc2c4138c05"

// Resolve elan once. Run the pinned executable directly, with no caller
// LEAN_PATH, local modules or cache wrapper. Like production, require a
// trusted, immutable toolchain directory throughout the adapter's life.
func prepare(ctx context.Context, dir string) (string, [32]byte, error) {
	var zero [32]byte
	launcher, err := lean.Resolve(ctx)
	if err != nil {
		return "", zero, err
	}
	cmd := exec.CommandContext(ctx, launcher, "--print-prefix")
	cmd.Dir = dir
	cmd.Env = lean.Environment()
	output, err := cmd.Output()
	if err != nil {
		return "", zero, err
	}
	root := strings.TrimSpace(string(output))
	if !filepath.IsAbs(root) {
		return "", zero, fmt.Errorf("invalid Lean sysroot")
	}
	exe := filepath.Join(root, "bin", "lean")
	command := func(args ...string) *exec.Cmd {
		c := exec.CommandContext(ctx, exe, args...)
		c.Dir = dir
		c.Env = []string{"LEAN_PATH=.", "LEAN_SYSROOT=" + filepath.Dir(filepath.Dir(c.Path))}
		return c
	}
	version, err := command("--version").Output()
	if err != nil || !lean.MatchesVersion(string(version)) || !strings.Contains(string(version), "commit "+build+",") {
		return "", zero, fmt.Errorf("unexpected Lean build %q", version)
	}
	if err := os.WriteFile(filepath.Join(dir, "Worker.lean"), source, 0600); err != nil {
		return "", zero, err
	}
	if err := os.WriteFile(filepath.Join(dir, "Run.lean"), []byte("import Worker\n"), 0600); err != nil {
		return "", zero, err
	}
	h := sha256.New()
	h.Write(version)
	h.Write(source)
	imports := filepath.Join(root, "lib", "lean")
	err = filepath.WalkDir(imports, func(path string, d os.DirEntry, e error) error {
		if e != nil {
			return e
		}
		if ctx.Err() != nil {
			return ctx.Err()
		}
		if d.IsDir() || filepath.Ext(path) != ".olean" {
			return nil
		}
		f, e := os.Open(path)
		if e != nil {
			return e
		}
		defer f.Close()
		digest := sha256.New()
		if _, e = io.Copy(digest, f); e != nil {
			return e
		}
		fmt.Fprintf(h, "%s\x00", strings.TrimPrefix(path, imports))
		h.Write(digest.Sum(nil))
		return nil
	})
	if err != nil {
		return "", zero, err
	}
	if b, err := command("-o", "Worker.olean", "Worker.lean").CombinedOutput(); err != nil {
		return "", zero, fmt.Errorf("build worker: %w: %s", err, b)
	}
	return exe, [32]byte(h.Sum(nil)), nil
}

type worker struct {
	cmd *exec.Cmd
	in  io.WriteCloser
	out *bufio.Reader
}

func (a *Adapter) stop() {
	if w := a.worker; w != nil {
		_ = w.cmd.Process.Kill()
		_ = w.in.Close()
		_ = w.cmd.Wait()
		a.worker = nil
	}
}
func (a *Adapter) start() error {
	c := exec.Command(a.exe, "--run", "Run.lean")
	c.Dir = a.dir
	c.Env = []string{"LEAN_PATH=.", "LEAN_SYSROOT=" + filepath.Dir(filepath.Dir(c.Path))}
	in, err := c.StdinPipe()
	if err != nil {
		return err
	}
	out, err := c.StdoutPipe()
	if err != nil {
		in.Close()
		return err
	}
	if err := c.Start(); err != nil {
		return err
	}
	a.worker = &worker{c, in, bufio.NewReaderSize(out, 4096)}

	return nil
}

func (w *worker) line() (string, error) {
	line, err := w.out.ReadSlice('\n')
	if err != nil {
		return "", err
	}
	if w.out.Buffered() != 0 {
		return "", fmt.Errorf("unsolicited reply")
	}
	return string(line[:len(line)-1]), nil
}

// exchange is serialized under the adapter's gate. Every transaction has
// a distinct token even after a crash or a caller repeating a request ID.
func (a *Adapter) exchange(ctx context.Context, id string, goal [32]byte, artifact string) (stats Stats, err error) {
	select {
	case <-ctx.Done():
		return stats, ctx.Err()
	case <-a.gate:
	}
	defer func() { a.gate <- struct{}{} }()
	if a.closed {
		return stats, fmt.Errorf("closed Lean adapter")
	}
	if ctx.Err() != nil {
		return stats, ctx.Err()
	}
	a.serial++
	h := sha256.New()
	h.Write(binary.BigEndian.AppendUint64(nil, a.serial))
	h.Write(goal[:])
	h.Write([]byte(id))
	token := fmt.Sprintf("%x", h.Sum(nil))
	launch := a.worker == nil
	t := time.Now()
	if launch {
		if err = a.start(); err != nil {
			return stats, err
		}
	}
	w := a.worker
	done := make(chan struct{})
	go func() {
		defer close(done)
		if launch {
			var greeting string
			greeting, err = w.line()
			stats.Launch = time.Since(t)
			if err != nil {
				return
			}
			if greeting != "ready" {
				err = fmt.Errorf("invalid worker greeting %q", greeting)
				return
			}
		}
		if _, err = io.WriteString(w.in, token+"\t"+artifact+"\n"); err != nil {
			return
		}
		var line string
		if line, err = w.line(); err == nil {
			err = parse(line, token, &stats)
		}
	}()
	select {
	case <-done:
	case <-ctx.Done():
		_ = w.cmd.Process.Kill()
		<-done
	}
	if ctx.Err() != nil {
		err = ctx.Err()
	}
	if a.mode == Fresh || (err != nil && err != errUnknown) {
		a.stop()
	}
	return
}
