#!/bin/sh
# docs/consolidation.md: hosts that cannot execute linux/386 binaries
# need a runner named go_linux_386_exec, such as QEMU i386.
set -eu
cat > /tmp/hello386.go <<'EOF'
package main
import "fmt"
func main() { fmt.Println("ok") }
EOF
GOARCH=386 go build -o /tmp/hello386 /tmp/hello386.go
if /tmp/hello386 > /tmp/hello386.out 2>/tmp/hello386.err; then
  echo "linux/386 binaries run on this kernel; go_linux_386_exec is not required"
  exit 0
fi
echo "direct linux/386 execution failed:"
cat /tmp/hello386.err
sudo apt-get update
sudo DEBIAN_FRONTEND=noninteractive apt-get install -y qemu-user
command -v qemu-i386
bindir="$HOME/.local/bin"
mkdir -p "$bindir"
cat > "$bindir/go_linux_386_exec" <<'EOF'
#!/bin/sh
exec qemu-i386 "$@"
EOF
chmod +x "$bindir/go_linux_386_exec"
if [ -n "${GITHUB_PATH:-}" ]; then
  echo "$bindir" >> "$GITHUB_PATH"
fi
"$bindir/go_linux_386_exec" /tmp/hello386
