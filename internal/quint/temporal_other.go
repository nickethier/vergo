//go:build !unix

package quint

import "os/exec"

// On non-Unix systems use exec.CommandContext's normal process cancellation.
func cancelTLCGroup(cmd *exec.Cmd) {}
