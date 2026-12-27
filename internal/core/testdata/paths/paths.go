// Package paths cleans and joins paths, for a comparison of the models with Go.
package paths

import (
	"path"
	"path/filepath"
)

func Clean(p string) string       { return path.Clean(p) }
func Safe(p string) string        { return path.Clean("/" + p) }
func Dir(p string) string         { return path.Dir(p) }
func Base(p string) string        { return path.Base(p) }
func Ext(p string) string         { return path.Ext(p) }
func Join(a, b string) string     { return path.Join(a, b) }
func FileClean(p string) string   { return filepath.Clean(p) }
func FileDir(p string) string     { return filepath.Dir(p) }
func FileBase(p string) string    { return filepath.Base(p) }
func FileExt(p string) string     { return filepath.Ext(p) }
func FileJoin(a, b string) string { return filepath.Join(a, b) }
func Slashes(p string) string     { return filepath.ToSlash(filepath.FromSlash(p)) }
