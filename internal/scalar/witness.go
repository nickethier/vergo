package scalar

import (
	"context"
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strconv"
	"strings"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/incremental"
	"github.com/nickethier/vergo/internal/logic"
)

// Execute only a selected unconditional root in trusted Go code. The marker
// must be written after observing false, so TestMain skipping the test or
// an unrelated failure cannot be mistaken for a refutation.
func reproduce(ctx context.Context, s incremental.Selection, r incremental.Report, id logic.ID, xs []uint64) (string, error) {
	var name string
	var args []string
	for _, root := range r.Roots {
		if root.Claim.ID() != id {
			continue
		}
		spec := root.Claim.Spec()
		if len(spec.Dependencies) != 0 || len(spec.Assumptions) != 0 {
			continue
		}
		name = root.Origin.Program
		for i, t := range spec.Inputs {
			x := xs[i]
			switch {
			case t == logic.Bool:
				args = append(args, strconv.FormatBool(x == 1))
			case t.Signed():
				shift := 64 - t.Bits()
				args = append(args, strconv.FormatInt(int64(x<<shift)>>shift, 10))
			default:
				args = append(args, strconv.FormatUint(x, 10))
			}
		}
		break
	}
	if name == "" {
		return "", nil
	}
	report, err := core.Rules(s.Dir, s.Run, s.Patterns...)
	if err != nil || len(report.Errors) > 0 {
		return "", errors.New("cannot rediscover witness root")
	}
	for _, rule := range report.Rules {
		if rule.Package+"."+rule.Name != name {
			continue
		}
		dir, err := os.MkdirTemp("", "vergo-confirm-")
		if err != nil {
			return "", err
		}
		defer os.RemoveAll(dir)
		file := filepath.Join(dir, "confirm_test.go")
		marker := filepath.Join(dir, "result")
		test := "TestVergoScalarWitness" + strings.TrimPrefix(filepath.Base(dir), "vergo-confirm-")
		src := fmt.Sprintf(`package %s
import("testing";"os")
func %s(t *testing.T){
 if !%s(%s){if err:=os.WriteFile(%q,[]byte("false"),0600);err!=nil{t.Fatal(err)}}
}
`, rule.PackageName, test, rule.Name, strings.Join(args, ","), marker)
		if err = os.WriteFile(file, []byte(src), 0600); err != nil {
			return "", err
		}
		parent, err := filepath.Abs(filepath.Join(s.Dir, filepath.Dir(rule.Location.File)))
		if err != nil {
			return "", err
		}
		overlay := filepath.Join(dir, "overlay.json")
		target := filepath.Join(parent, test+"_test.go")
		if _, err := os.Lstat(target); !os.IsNotExist(err) {
			return "", errors.New("unsafe witness overlay path")
		}
		data, err := json.Marshal(map[string]map[string]string{"Replace": {target: file}})
		if err != nil {
			return "", err
		}
		if err = os.WriteFile(overlay, data, 0600); err != nil {
			return "", err
		}
		cmd := exec.CommandContext(ctx, "go", "test", "-count=1", "-overlay", overlay, "-run", "^"+test+"$", rule.Tested)
		cmd.Dir = s.Dir
		if err = cmd.Run(); err != nil {
			return "", fmt.Errorf("Go witness run failed: %w", err)
		}
		b, err := os.ReadFile(marker)
		if err != nil || string(b) != "false" {
			return "", errors.New("Go did not reproduce model witness")
		}
		return name + "(" + strings.Join(args, ", ") + ")", nil
	}
	return "", errors.New("witness root missing")
}
