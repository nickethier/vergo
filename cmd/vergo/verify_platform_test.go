package main

import (
	"io"
	"os"
	"strings"
	"sync"
	"testing"

	"github.com/nickethier/vergo/internal/evidence"
	"github.com/nickethier/vergo/internal/manifest"
)

// Build and replay both targets concurrently, without running Lean. The two
// entry points exist only in their respective build contexts. The process
// target deliberately matches neither of them.
func TestConcurrentVerificationPlatforms(t *testing.T) {
	root := verifyFixture(t)
	t.Setenv("GOOS", "darwin")
	t.Setenv("GOARCH", "arm64")
	t.Setenv("GOAMD64", "v3")
	file, err := manifest.Load(root)
	if err != nil {
		t.Fatal(err)
	}
	plan, err := verificationPlan(file, []string{"left"})
	if err != nil || len(plan) != 2 {
		t.Fatal(err, plan)
	}
	for i := range plan {
		_, arch, _ := strings.Cut(plan[i].check.Platform, "/")
		name := "Only" + arch
		writeVerifyFixture(t, "only_linux_"+arch+".go", "package verifyfixture\nfunc "+name+"(x uint64) uint64{return x}\nfunc Discount(x,y float64)float64{return x-x*y}\n")
		plan[i].target.Func = name
	}
	var wg sync.WaitGroup
	start := make(chan struct{})
	for _, pc := range plan {
		wg.Go(func() {
			<-start
			platform := pc.check.Platform
			bits := 64
			if platform == "linux/386" {
				bits = 32
			}
			a, err := pc.checkRequest()
			if err != nil {
				t.Error(err)
				return
			}
			called := false
			err = a.execute(io.Discard, func(report map[string]any) error {
				called = true
				build := report["build"].(evidence.Manifest)
				if build.GOOS+"/"+build.GOARCH != platform || report["int_bits"] != bits {
					t.Errorf("%s got %s/%s, %v bits", platform, build.GOOS, build.GOARCH, report["int_bits"])
				}
				if os.Getenv("GOOS") != "darwin" || os.Getenv("GOARCH") != "arm64" {
					t.Error("verification changed the caller's environment")
				}
				return nil
			})
			if err != nil || !called {
				t.Errorf("replay on %s: %v", platform, err)
			}
			// GOAMD64=v3 permits fused products. The same source on 386 does not.
			pc.target.Func = "Discount"
			_, err = pc.loadFunction(root)
			if bits == 32 && err != nil || bits == 64 && (err == nil || !strings.Contains(err.Error(), "may join")) {
				t.Errorf("floating-point check on %s: %v", platform, err)
			}
		})
	}
	close(start)
	wg.Wait()
}
