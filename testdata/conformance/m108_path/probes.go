// Package paths cleans and joins paths with slashes.
package paths

import (
	"path"
	"path/filepath"
)

// Safe is the usual way to keep a path below a root.
func Safe(p string) string { return path.Clean("/" + p) }

// SafeFile does the same with the rules of the file system.
func SafeFile(p string) string { return filepath.Clean("/" + p) }

func Clean(p string) string           { return path.Clean(p) }
func Dir(p string) string             { return path.Dir(p) }
func Join(a, b string) string         { return path.Join(a, b) }
func Base(p string) string            { return path.Base(p) }
func Extension(p string) string       { return path.Ext(p) }
func FileClean(p string) string       { return filepath.Clean(p) }
func FileDir(p string) string         { return filepath.Dir(p) }
func FileJoin(a, b string) string     { return filepath.Join(a, b) }
func FileBase(p string) string        { return filepath.Base(p) }
func Slashes(p string) string         { return filepath.ToSlash(filepath.FromSlash(p)) }
func Split(p string) (string, string) { return path.Split(p) }
func Absolute(p string) bool          { return path.IsAbs(p) }

// Upload puts a file name of a user below a fixed directory.
func Upload(name string) string { return path.Join("/srv", path.Clean("/"+name)) }
