package shop

import "strings"

func RuleDownloadPathRooted(name string) bool { return strings.HasPrefix(DownloadPath(name), "/") }
func RuleDownloadPathNoParent(name string) bool {
	return !strings.Contains(DownloadPath(name)+"/", "/../")
}
func RuleDownloadPathOneSlash(name string) bool { return !strings.Contains(DownloadPath(name), "//") }
func RuleDownloadPathLength(name string) bool   { return len(DownloadPath(name)) <= len(name)+1 }
func RuleReceiptFileNoParent(name string) bool {
	return !strings.Contains(ReceiptFile(name)+"/", "/../")
}

// A name such as "a..b" is fine.
func RuleDownloadPathNoDots(name string) bool { return !strings.Contains(DownloadPath(name), "..") }

// A product named ".." leads out of the photos.
func RulePhotoStaysInside(product, file string) bool {
	return strings.HasPrefix(PhotoAddress(product, file), "/photos")
}
