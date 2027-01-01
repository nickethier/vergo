package incremental

import (
	"bytes"
	"crypto/sha256"
	"encoding/binary"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"

	"github.com/nickethier/vergo/internal/engine"
	"github.com/nickethier/vergo/internal/logic"
)

// Both v1 formats fit. The caller owns a private directory and its
// lifetime. An entry contains no decision, policy or source metadata.
const maxArtifactBytes = 1 << 20

// Build the entire expected prefix locally. Never parse a stored length
// or use a format string as part of a path.
func cacheKey(dir string, goal *logic.Obligation, format string) (string, []byte, error) {
	if goal == nil || len(format) == 0 || len(format) > 255 {
		return "", nil, fmt.Errorf("%w: invalid artifact key", ErrInvalid)
	}
	canonical := goal.Bytes()
	if len(canonical) == 0 {
		return "", nil, fmt.Errorf("%w: uninitialized goal", ErrInvalid)
	}
	path := filepath.Join(dir, fmt.Sprintf("%x-%x.v1", goal.ID(), sha256.Sum256([]byte(format))))
	prefix := append([]byte("vergo.artifact.v1\x00"), byte(len(format)))
	prefix = append(prefix, format...)
	prefix = binary.BigEndian.AppendUint32(prefix, uint32(len(canonical)))
	return path, append(prefix, canonical...), nil
}

// A hit is a candidate for fresh checking. The digest detects damaged
// bytes but cannot authenticate the artifact.
func loadArtifact(dir string, goal *logic.Obligation, format string) (*engine.Artifact, error) {
	if dir == "" {
		return nil, nil
	}
	path, prefix, err := cacheKey(dir, goal, format)
	if err != nil {
		return nil, err
	}
	info, err := os.Lstat(path)
	if errors.Is(err, os.ErrNotExist) {
		return nil, nil
	}
	if err != nil {
		return nil, err
	}
	if !info.Mode().IsRegular() {
		return nil, fmt.Errorf("%w: non-regular cache entry", ErrInvalid)
	}
	f, err := os.Open(path)
	if err != nil {
		return nil, err
	}
	defer f.Close()
	limit := len(prefix) + sha256.Size + maxArtifactBytes
	data, err := io.ReadAll(io.LimitReader(f, int64(limit)+1))
	if err != nil {
		return nil, err
	}
	if len(data) > limit || len(data) <= len(prefix)+sha256.Size || !bytes.HasPrefix(data, prefix) {
		return nil, fmt.Errorf("%w: malformed or mismatched cache entry", ErrInvalid)
	}
	body := data[len(prefix):]
	payload := body[sha256.Size:]
	if sha256.Sum256(payload) != [sha256.Size]byte(body[:sha256.Size]) {
		return nil, fmt.Errorf("%w: artifact digest mismatch", ErrInvalid)
	}
	return &engine.Artifact{Format: format, Bytes: payload}, nil
}

func saveArtifact(dir string, goal *logic.Obligation, artifact engine.Artifact) error {
	if dir == "" {
		return nil
	}
	path, prefix, err := cacheKey(dir, goal, artifact.Format)
	if err != nil {
		return err
	}
	if len(artifact.Bytes) == 0 || len(artifact.Bytes) > maxArtifactBytes {
		return fmt.Errorf("%w: invalid artifact size", ErrInvalid)
	}
	if err := os.MkdirAll(dir, 0700); err != nil {
		return err
	}
	f, err := os.CreateTemp(dir, ".artifact-*")
	if err != nil {
		return err
	}
	defer os.Remove(f.Name())
	digest := sha256.Sum256(artifact.Bytes)
	_, writeErr := f.Write(append(append(prefix, digest[:]...), artifact.Bytes...))
	closeErr := f.Close()
	if err := errors.Join(writeErr, closeErr); err != nil {
		return err
	}
	return os.Rename(f.Name(), path)
}
