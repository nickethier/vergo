//go:build unix

package quint

import (
	"errors"
	"os"
	"os/exec"
	"syscall"
)

// Quint runs the translator and TLC as child processes. Killing only Node on
// timeout would allow an infinite model to consume resources indefinitely.
func cancelTLCGroup(cmd *exec.Cmd) {
	cmd.SysProcAttr = &syscall.SysProcAttr{Setpgid: true}
	cmd.Cancel = func() error {
		err := syscall.Kill(-cmd.Process.Pid, syscall.SIGKILL)
		if errors.Is(err, syscall.ESRCH) {
			return os.ErrProcessDone
		}
		return err
	}
}
