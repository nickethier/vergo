package main

import (
	"crypto/sha256"
	"encoding/hex"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
)

type excerptSpec struct {
	ID, File, Start, End string
	EndIncl              bool
}

func excerptAll(root, commit, repo string, specs []excerptSpec) ([]Excerpt, error) {
	var out []Excerpt
	for _, s := range specs {
		ex, err := excerptOne(root, commit, repo, s)
		if err != nil {
			return nil, err
		}
		out = append(out, ex)
	}
	return out, nil
}

func excerptOne(root, commit, repo string, s excerptSpec) (Excerpt, error) {
	body, err := gitShow(root, commit, s.File)
	if err != nil {
		return Excerpt{}, err
	}
	sum := sha256.Sum256(body)
	text := string(body)
	start := strings.Index(text, s.Start)
	if start < 0 {
		return Excerpt{}, fmt.Errorf("excerpt %s: start anchor %q not in %s", s.ID, s.Start, s.File)
	}
	if strings.Count(text, s.Start) != 1 {
		return Excerpt{}, fmt.Errorf("excerpt %s: start anchor %q matches %d times in %s", s.ID, s.Start, strings.Count(text, s.Start), s.File)
	}
	rest := text[start:]
	endRel := strings.Index(rest, s.End)
	if s.End == "" {
		endRel = len(rest)
	} else if endRel < 0 {
		return Excerpt{}, fmt.Errorf("excerpt %s: end anchor %q not in %s after start", s.ID, s.End, s.File)
	} else if s.EndIncl {
		endRel += len(s.End)
	}
	chunk := rest[:endRel]
	startLine := 1 + strings.Count(text[:start], "\n")
	endLine := startLine + strings.Count(chunk, "\n")
	if strings.HasSuffix(chunk, "\n") && endLine > startLine {
		endLine--
	}
	return Excerpt{
		ID:         s.ID,
		File:       s.File,
		StartLine:  startLine,
		EndLine:    endLine,
		Commit:     commit,
		FileSHA256: hex.EncodeToString(sum[:]),
		Text:       strings.TrimRight(chunk, "\n") + "\n",
		URL:        fmt.Sprintf("%s/blob/%s/%s#L%d-L%d", strings.TrimRight(repo, "/"), commit, s.File, startLine, endLine),
	}, nil
}

func gitShow(root, commit, file string) ([]byte, error) {
	cmd := exec.Command("git", "-C", root, "show", commit+":"+file)
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("git show %s:%s: %w", commit, file, err)
	}
	return out, nil
}

func fileSHA(path string) (string, error) {
	b, err := os.ReadFile(path)
	if err != nil {
		return "", err
	}
	sum := sha256.Sum256(b)
	return hex.EncodeToString(sum[:]), nil
}

func mustOnce(text, needle, what string) error {
	n := strings.Count(text, needle)
	if n != 1 {
		return fmt.Errorf("%s: %q occurs %d times, want 1", what, needle, n)
	}
	return nil
}

func writeFile(path string, data []byte) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, data, 0o644)
}
