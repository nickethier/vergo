package library

import (
	"fmt"
	"os"
	"testing"
)

// TestNativeEnvironment prints what the functions return for some variables.
func TestNativeEnvironment(t *testing.T) {
	for i, c := range []struct {
		region, port string
		set          bool
	}{{"", "", false}, {"", "", true}, {"eu", "80", true}, {"us", "70000", true}, {"x y", "a", true}, {"-", "-1", true}} {
		t.Setenv("VERGO_REGION", c.region)
		t.Setenv("VERGO_PORT", c.port)
		if !c.set {
			os.Unsetenv("VERGO_REGION")
			os.Unsetenv("VERGO_PORT")
		}
		fmt.Printf("environment %d %t %q %q %q %q %d %d %t\n", i, c.set, c.region, c.port, Region("", "none"), Region("given", "none"), Port(), Missing([]string{"VERGO_REGION", "VERGO_NOT_SET", "VERGO_PORT"}), Steady())
	}
}
