package main

import (
	"os"
	"path/filepath"
	"testing"
)

func TestHandWrittenChunksHaveSources(t *testing.T) {
	root, err := repoRoot()
	if err != nil {
		t.Fatal(err)
	}
	if err := checkHandSources(root, handWrittenChunks()); err != nil {
		t.Fatal(err)
	}
}

func TestHandWrittenChunkWithoutSourceFails(t *testing.T) {
	root, err := repoRoot()
	if err != nil {
		t.Fatal(err)
	}
	hand := []handChunk{{Title: "missing", Source: ""}}
	if err := checkHandSources(root, hand); err == nil {
		t.Fatal("expected a missing source to fail")
	}
	hand = []handChunk{{Title: "bad", Source: "memory"}}
	if err := checkHandSources(root, hand); err == nil {
		t.Fatal("expected a source that is neither a file path nor a stop anchor to fail")
	}
	if _, err := os.Stat(filepath.Join(root, "experiments/tour/artifact/fenced/lease.go")); err != nil {
		t.Fatal(err)
	}
}
