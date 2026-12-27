package shop

import (
	"path"
	"path/filepath"
	"strings"
)

// DownloadPath is where the shop keeps a file that a customer asks for by name.
// The name can hold anything, but the path stays below the root.
func DownloadPath(name string) string { return path.Clean("/" + name) }

// ReceiptFile does the same for a receipt on disk.
func ReceiptFile(name string) string { return filepath.Clean("/" + name) }

// PhotoAddress is the address of a photo below the photos of a product.
func PhotoAddress(product, file string) string { return path.Join("/photos", product, file) }

// Hidden reports whether a path has an element that starts with a dot.
func Hidden(name string) bool { return strings.Contains(DownloadPath(name), "/.") }
