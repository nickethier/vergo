package main

import (
	"encoding/json"
	"errors"
	"fmt"
	"os"
	"os/exec"
	"path/filepath"
	"strings"
	"time"
)

const (
	timeFile = "testdata/modules/scan-time.yaml"
	rounds   = 3    // The fastest scan counts, because other work only slows one down.
	maxRatio = 1.25 // New language support may cost some time, and runners vary.
)

// cost is the best result of several scans of one module.
type cost struct {
	time      time.Duration
	allocated uint64
	accepted  int
}

// comparison is the cost of scanning a module with two versions of Vergo.
type comparison struct {
	module
	before, now cost
}

// compareSince scans the modules in timeFile with an older version and with the
// current code, and fails if the current code is clearly slower.
func compareSince(version string) error {
	pins, err := readPins(timeFile)
	if err != nil {
		return fmt.Errorf("run modbench from the repository root: %w", err)
	}
	work, err := os.MkdirTemp("", "vergo-scan-time-*")
	if err != nil {
		return err
	}
	defer os.RemoveAll(work)

	older, current := filepath.Join(work, "older"), filepath.Join(work, "current")
	if err := buildVersion(version, filepath.Join(work, "source"), older); err != nil {
		return err
	}
	if err := build(".", current); err != nil {
		return err
	}
	if err := fixBuildContext(); err != nil {
		return err
	}
	var all []comparison
	for i, m := range pins {
		dir := filepath.Join(work, fmt.Sprint(i))
		if err := download(m, dir); err != nil {
			return fmt.Errorf("%s@%s: %w", m.Path, m.Version, err)
		}
		c := comparison{module: m}
		// Taking turns spreads a slow spell of the machine over both versions.
		for range rounds {
			for _, side := range []struct {
				binary string
				best   *cost
			}{{older, &c.before}, {current, &c.now}} {
				if err := timeScan(side.binary, dir, side.best); err != nil {
					return fmt.Errorf("%s@%s: %w", m.Path, m.Version, err)
				}
			}
		}
		fmt.Println(c.line(version))
		all = append(all, c)
	}
	return slower(version, all)
}

func (c comparison) line(version string) string {
	side := func(x cost) string {
		return fmt.Sprintf("%.1f s, %.1f GB allocated, %d functions accepted", x.time.Seconds(), float64(x.allocated)/1e9, x.accepted)
	}
	return fmt.Sprintf("%s@%s: %s: %s; now: %s", c.Path, c.Version, version, side(c.before), side(c.now))
}

// slower names the modules that take clearly longer than before, except those
// where the reason is written down.
func slower(version string, all []comparison) error {
	var errs []error
	for _, c := range all {
		if ratio := c.now.time.Seconds() / c.before.time.Seconds(); ratio > maxRatio && c.Slower == "" {
			errs = append(errs, fmt.Errorf("scanning %s takes %.1f s, %.2f times the %.1f s of %s. The limit is %.2f times. If this is worth it, give the module a `slower` entry with the reason in %s",
				c.Path, c.now.time.Seconds(), ratio, c.before.time.Seconds(), version, maxRatio, timeFile))
		}
	}
	return errors.Join(errs...)
}

func timeScan(binary, dir string, best *cost) error {
	cmd := exec.Command(binary, "scan", "--json", "./...")
	cmd.Dir = dir
	var stderr strings.Builder
	cmd.Stderr = &stderr
	start := time.Now()
	out, err := cmd.Output()
	took := time.Since(start)
	if err != nil {
		return fmt.Errorf("%w\n%s", err, stderr.String())
	}
	var report struct {
		Result struct {
			Stats struct {
				Candidates     int    `json:"candidates"`
				AllocatedBytes uint64 `json:"allocated_bytes"`
			} `json:"stats"`
		} `json:"result"`
	}
	if err := json.Unmarshal(out, &report); err != nil {
		return err
	}
	stats := report.Result.Stats
	if stats.Candidates == 0 {
		return errors.New("the scan accepts no function, so its time says nothing")
	}
	if best.time == 0 || took < best.time {
		*best = cost{took, stats.AllocatedBytes, stats.Candidates}
	}
	return nil
}

// buildVersion builds Vergo as it was at a tag or commit.
func buildVersion(version, dir, output string) error {
	if out, err := exec.Command("git", "worktree", "add", "--detach", dir, version).CombinedOutput(); err != nil {
		return fmt.Errorf("check out %s: %w\n%s", version, err, out)
	}
	return errors.Join(build(dir, output), exec.Command("git", "worktree", "remove", "--force", dir).Run())
}

func build(dir, output string) error {
	cmd := exec.Command("go", "build", "-o", output, "./cmd/vergo")
	cmd.Dir = dir
	if out, err := cmd.CombinedOutput(); err != nil {
		return fmt.Errorf("build Vergo in %s: %w\n%s", dir, err, out)
	}
	return nil
}
