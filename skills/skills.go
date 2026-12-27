// Package skills holds the skills that teach coding agents to work with Vergo.
// vergo setup writes them into a module, and tools that install skills from a
// repository find them here.
package skills

import "embed"

// Files holds one directory for each skill.
//
//go:embed vergo
var Files embed.FS
