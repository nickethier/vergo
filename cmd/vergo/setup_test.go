package main

import (
	"archive/tar"
	"bytes"
	"crypto/sha256"
	"encoding/json"
	"fmt"
	"io"
	"io/fs"
	"net/http"
	"net/http/httptest"
	"os"
	"os/exec"
	"path"
	"path/filepath"
	"regexp"
	"runtime"
	"slices"
	"strings"
	"testing"

	"github.com/klauspost/compress/zstd"
	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/testutil"
	"github.com/nickethier/vergo/skills"
	"go.yaml.in/yaml/v3"
)

// The tests choose Lean through PATH, so a Lean from vergo setup must not
// take its place. They also use modules in testdata, which are not in go.work.
func TestMain(m *testing.M) {
	home, err := os.MkdirTemp("", "vergo-test-home-*")
	if err != nil {
		panic(err)
	}
	os.Setenv("VERGO_HOME", home)
	testutil.IgnoreWorkspace()
	code := m.Run()
	os.RemoveAll(home)
	os.Exit(code)
}

// setupFixture enters a new module on a machine without Lean, with a small
// release to install. It returns the messages and the number of downloads.
func setupFixture(t *testing.T, input string) (messages *bytes.Buffer, downloads *int) {
	t.Helper()
	goPath, err := exec.LookPath("go")
	if err != nil {
		t.Fatal(err)
	}
	if _, err := os.Stat(filepath.Join(filepath.Dir(goPath), "lean")); err == nil {
		t.Skip("Go and Lean share a tool directory")
	}
	t.Setenv("PATH", filepath.Dir(goPath)+":/usr/bin:/bin")
	if _, err := exec.LookPath("lean"); err == nil {
		t.Skip("Lean is a system package")
	}
	t.Setenv("VERGO_HOME", filepath.Join(t.TempDir(), "home"))
	t.Chdir(t.TempDir())
	writeSetupFile(t, "go.mod", "module example.org/setup\n\ngo 1.26\n")

	const script = "#!/bin/sh\n[ \"$1\" = --print-prefix ] && { cd \"${0%/bin/lean}\" && pwd; exit; }\necho 'Lean (version 4.22.0, test)'\n"
	var archive bytes.Buffer
	z, err := zstd.NewWriter(&archive)
	if err != nil {
		t.Fatal(err)
	}
	w := tar.NewWriter(z)
	if err := w.WriteHeader(&tar.Header{Name: "lean/bin/lean", Typeflag: tar.TypeReg, Mode: 0755, Size: int64(len(script))}); err != nil {
		t.Fatal(err)
	}
	if _, err := io.WriteString(w, script); err != nil {
		t.Fatal(err)
	}
	if err := w.Close(); err != nil {
		t.Fatal(err)
	}
	if err := z.Close(); err != nil {
		t.Fatal(err)
	}
	downloads = new(int)
	server := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, _ *http.Request) {
		*downloads++
		w.Write(archive.Bytes())
	}))
	t.Cleanup(server.Close)
	messages = new(bytes.Buffer)
	oldRelease, oldStdin, oldStderr := leanRelease, setupStdin, setupStderr
	t.Cleanup(func() { leanRelease, setupStdin, setupStderr = oldRelease, oldStdin, oldStderr })
	setupStdin, setupStderr = strings.NewReader(input), messages
	noLibrary(t)
	leanRelease = func(string) (lean.Release, bool) {
		return lean.Release{URL: server.URL, Size: int64(archive.Len()), SHA256: fmt.Sprintf("%x", sha256.Sum256(archive.Bytes())), Unpacked: 1e9}, true
	}
	return messages, downloads
}

// noLibrary keeps setup from compiling a real proof library, which takes a minute.
func noLibrary(t *testing.T) {
	old := setupLibraries
	t.Cleanup(func() { setupLibraries = old })
	setupLibraries = func(bool) libraries { return nil }
}

func writeSetupFile(t *testing.T, name, text string) {
	t.Helper()
	if err := os.MkdirAll(filepath.Dir(name), 0755); err != nil {
		t.Fatal(err)
	}
	if err := os.WriteFile(name, []byte(text), 0644); err != nil {
		t.Fatal(err)
	}
}

func readSetupFile(t *testing.T, name string) string {
	t.Helper()
	b, err := os.ReadFile(name)
	if err != nil {
		t.Fatal(err)
	}
	return string(b)
}

func TestSetup(t *testing.T) {
	messages, downloads := setupFixture(t, "y\n")
	var out bytes.Buffer
	if err := run([]string{"setup"}, &out); err != nil {
		t.Fatal(err, messages)
	}
	dir, err := lean.Dir()
	if err != nil {
		t.Fatal(err)
	}
	plan, _, asked := strings.Cut(messages.String(), "Go ahead?")
	for _, part := range []string{"Download  0 MB from http://", "Into      " + dir + " (1.0 GB on disk)", "SHA-256", "Create    .agents/skills/vergo/SKILL.md", "Create    .claude/skills/vergo (a link", "Create    AGENTS.md"} {
		if !asked || !strings.Contains(plan, part) {
			t.Errorf("the plan lacks %q:\n%s", part, messages)
		}
	}
	if !strings.Contains(out.String(), "Installed Lean 4.22.0 in "+dir) || !strings.Contains(readSetupFile(t, "AGENTS.md"), "(.agents/skills/vergo/SKILL.md)") {
		t.Errorf("unexpected result:\n%s", &out)
	}
	for name, text := range skillFiles(t) {
		for _, dir := range []string{".agents/skills", ".claude/skills"} {
			if readSetupFile(t, filepath.Join(dir, name)) != text {
				t.Errorf("%s/%s is not the skill", dir, name)
			}
		}
	}
	if _, _, err := leanIdentity(); err != nil {
		t.Error("Vergo does not find the Lean it installed:", err)
	}

	// Running it again has nothing to ask, download or change.
	messages.Reset()
	before := readSetupFile(t, "AGENTS.md")
	var report setupReport
	if err := json.Unmarshal(moduleJSON(t, "", "setup"), &report); err != nil {
		t.Fatal(err)
	}
	if report.Lean.Status != "present" || len(report.Files) != 0 || messages.Len() != 0 || *downloads != 1 || readSetupFile(t, "AGENTS.md") != before {
		t.Errorf("the second run was not idle: %+v, %d downloads\n%s", report, *downloads, messages)
	}

	// A broken install is reported, and not removed.
	writeSetupFile(t, filepath.Join(dir, "bin", "lean"), "#!/bin/sh\nexit 1\n")
	moduleJSON(t, "lean_install_failed", "setup", "-yes")
	if *downloads != 1 {
		t.Error("downloaded over a broken install")
	}
}

func TestSetupChangesNothingWithoutConsent(t *testing.T) {
	for _, test := range []struct {
		name, input, code string
		args              []string
	}{
		{"no", "n\n", "cancelled", nil},
		{"empty answer", "\n", "cancelled", nil},
		{"end of input", "", "confirmation_required", nil},
		{"json", "y\n", "confirmation_required", []string{"--json"}},
		{"not a terminal", "pipe", "confirmation_required", nil},
	} {
		t.Run(test.name, func(t *testing.T) {
			messages, downloads := setupFixture(t, test.input)
			if test.input == "pipe" {
				r, w, err := os.Pipe()
				if err != nil {
					t.Fatal(err)
				}
				defer r.Close()
				defer w.Close() // stays open, so reading from it would hang
				setupStdin = r
			}
			err := run(append([]string{"setup"}, test.args...), io.Discard)
			if failure, ok := err.(*moduleFailure); !ok || failure.Code != test.code {
				t.Fatalf("got %v, want %s", err, test.code)
			}
			if !strings.Contains(messages.String(), "Download  ") {
				t.Errorf("no plan:\n%s", messages)
			}
			files, _ := os.ReadDir(".")
			if _, err := os.Stat(os.Getenv("VERGO_HOME")); *downloads != 0 || len(files) != 1 || !os.IsNotExist(err) {
				t.Errorf("%d downloads, files %v, home %v", *downloads, files, err)
			}
		})
	}
}

func TestSetupKeepsYourInstructions(t *testing.T) {
	const mine = "# Mine\r\n\r\nUse tabs."
	for _, test := range []struct {
		name    string
		files   map[string]string
		links   map[string]string
		changed []string // files that gain a section
		note    string
	}{
		{name: "agents", files: map[string]string{"AGENTS.md": mine}, changed: []string{"AGENTS.md"}},
		{name: "claude only", files: map[string]string{"CLAUDE.md": mine}, changed: []string{"CLAUDE.md"}},
		{name: "claude directory", files: map[string]string{".claude/CLAUDE.md": mine}, changed: []string{".claude/CLAUDE.md"}},
		{name: "both", files: map[string]string{"AGENTS.md": mine, "CLAUDE.md": mine}, changed: []string{"AGENTS.md", "CLAUDE.md"}},
		{name: "import", files: map[string]string{"AGENTS.md": mine, "CLAUDE.md": "See @AGENTS.md\n"}, changed: []string{"AGENTS.md"}},
		{name: "link", files: map[string]string{"AGENTS.md": mine}, links: map[string]string{"CLAUDE.md": "AGENTS.md"}, changed: []string{"AGENTS.md"}},
		{name: "already linked", files: map[string]string{"AGENTS.md": "Read .agents/skills/vergo/SKILL.md\n"}},
		{name: "empty", files: map[string]string{"AGENTS.md": ""}, changed: []string{"AGENTS.md"}},
		{name: "edited skill", files: map[string]string{".agents/skills/vergo/SKILL.md": "Ours.\n", "AGENTS.md": mine}, changed: []string{"AGENTS.md"}, note: "differs"},
		{name: "older Vergo", files: map[string]string{"VERGO.md": "<!-- Written by vergo setup. -->\n", "AGENTS.md": "Read [VERGO.md](VERGO.md).\n"}, note: "replaces it"},
		{name: "unrelated VERGO.md", files: map[string]string{"VERGO.md": "notes\n", "AGENTS.md": "Read VERGO.md\n"}, changed: []string{"AGENTS.md"}},
		{name: "other skills", files: map[string]string{"AGENTS.md": mine, ".agents/skills/x/SKILL.md": mine}, links: map[string]string{".claude": ".agents"}, changed: []string{"AGENTS.md"}},
		{name: "skills outside", files: map[string]string{"AGENTS.md": mine}, links: map[string]string{".claude": ".."}, changed: []string{"AGENTS.md"}, note: "Claude Code may not find"},
		{name: "link outside", links: map[string]string{"AGENTS.md": "../outside.md"}, note: "Add this to it yourself"},
	} {
		t.Run(test.name, func(t *testing.T) {
			messages, _ := setupFixture(t, "")
			writeSetupFile(t, "../outside.md", mine)
			for name, text := range test.files {
				writeSetupFile(t, name, text)
			}
			for name, target := range test.links {
				if err := os.Symlink(target, name); err != nil {
					t.Fatal(err)
				}
			}
			var out bytes.Buffer
			if err := run([]string{"setup", "-yes", "-lean=false"}, &out); err != nil {
				t.Fatal(err)
			}
			for name, old := range test.files {
				added, kept := strings.CutPrefix(readSetupFile(t, name), old)
				want := false
				for _, c := range test.changed {
					want = want || c == name
				}
				if !kept || want != strings.Contains(added, "## Vergo rules") || !want && added != "" {
					t.Errorf("%s: kept %v, added %q", name, kept, added)
				}
				if want {
					_, link, _ := strings.Cut(added, "[vergo skill](")
					link, _, _ = strings.Cut(link, ")")
					if _, err := os.Stat(filepath.Join(filepath.Dir(name), link)); err != nil {
						t.Error("broken link:", err)
					}
				}
			}
			if readSetupFile(t, "../outside.md") != mine {
				t.Error("changed a file outside the module")
			}
			if _, had := test.files["AGENTS.md"]; !had && len(test.links) == 0 {
				if _, err := os.Lstat("AGENTS.md"); err == nil {
					t.Error("created AGENTS.md next to other instructions")
				}
			}
			if said := messages.String() + out.String(); test.note != "" && !strings.Contains(said, test.note) {
				t.Errorf("missing %q in\n%s", test.note, said)
			}
			// A second run adds nothing more.
			before := map[string]string{}
			for _, name := range test.changed {
				before[name] = readSetupFile(t, name)
			}
			moduleJSON(t, "", "setup", "-lean=false")
			for name, text := range before {
				if readSetupFile(t, name) != text {
					t.Errorf("%s changed again", name)
				}
			}
		})
	}
}

func TestSetupInPartOfARepository(t *testing.T) {
	messages, downloads := setupFixture(t, "")
	writeSetupFile(t, ".git/HEAD", "")
	writeSetupFile(t, "CLAUDE.md", "Ours.\n")
	writeSetupFile(t, "svc/pay/go.mod", "module example.org/pay\n\ngo 1.26\n")
	t.Chdir("svc/pay")
	moduleJSON(t, "", "setup", "-yes", "-lean=false")
	if !strings.Contains(messages.String(), "(svc/pay/.agents/skills/vergo/SKILL.md)") || readSetupFile(t, "../../CLAUDE.md") != "Ours.\n" || *downloads != 0 {
		t.Errorf("unexpected plan:\n%s", messages)
	}
}

func TestSetupOutsideAModule(t *testing.T) {
	_, downloads := setupFixture(t, "")
	if err := os.Remove("go.mod"); err != nil {
		t.Fatal(err)
	}
	moduleJSON(t, "no_module", "setup", "-yes", "-lean=false")
	moduleJSON(t, "invalid_arguments", "setup", "-lean=false", "-guide=false")
	moduleJSON(t, "invalid_arguments", "setup", "extra")
	moduleJSON(t, "", "setup", "-yes")
	if files, _ := os.ReadDir("."); *downloads != 1 || len(files) != 0 {
		t.Errorf("%d downloads, files %v", *downloads, files)
	}
	leanRelease = func(string) (lean.Release, bool) { return lean.Release{}, false }
	t.Setenv("VERGO_HOME", t.TempDir())
	moduleJSON(t, "unsupported_platform", "setup", "-yes")
}

// skillFiles returns the text of each file of the skill by its path, such as
// vergo/SKILL.md.
func skillFiles(t *testing.T) map[string]string {
	t.Helper()
	files := map[string]string{}
	err := fs.WalkDir(skills.Files, ".", func(name string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		text, err := skills.Files.ReadFile(name)
		files[name] = string(text)
		return err
	})
	if err != nil {
		t.Fatal(err)
	}
	return files
}

// Agents skip a skill whose header breaks the format of agentskills.io.
func TestSkillFormat(t *testing.T) {
	files := skillFiles(t)
	parts := strings.SplitN(files["vergo/SKILL.md"], "---\n", 3)
	if len(parts) != 3 || parts[0] != "" {
		t.Fatal("SKILL.md has no header")
	}
	var header struct{ Name, Description string }
	if err := yaml.Unmarshal([]byte(parts[1]), &header); err != nil {
		t.Fatal(err)
	}
	if header.Name != "vergo" || header.Description == "" || len(header.Description) > 1024 {
		t.Errorf("name %q, description of %d bytes", header.Name, len(header.Description))
	}
	links := regexp.MustCompile(`\]\(([^)]+)\)`)
	for name, text := range files {
		for _, match := range links.FindAllStringSubmatch(text, -1) {
			target, anchor, _ := strings.Cut(match[1], "#")
			var linked string
			if repo, ok := strings.CutPrefix(target, "https://github.com/nickethier/vergo/blob/main/"); ok {
				data, err := os.ReadFile(filepath.Join("../..", repo))
				if err != nil {
					t.Error(name, err)
				}
				linked = string(data)
			} else if strings.Contains(target, ":") {
				continue
			} else if linked = files[path.Join(path.Dir(name), target)]; linked == "" {
				t.Errorf("%s: broken link %s", name, match[1])
			}
			if anchor != "" && !hasAnchor(linked, anchor) {
				t.Errorf("%s: no such section %s", name, match[1])
			}
		}
	}
}

// The skill shows rules and names commands. Both must stay real.
func TestSkillExamples(t *testing.T) {
	files := skillFiles(t)
	setupFixture(t, "")
	blocks := strings.Split(files["vergo/references/rules.md"], "```go\n")
	if len(blocks) != 3 {
		t.Fatalf("%d examples, want the code and its rules", len(blocks)-1)
	}
	code, _, _ := strings.Cut(blocks[1], "```")
	rules, _, _ := strings.Cut(blocks[2], "```")
	writeSetupFile(t, "pay.go", "package pay\n\nimport \"strings\"\n\n"+code)
	writeSetupFile(t, "pay_test.go", "package pay\n\n"+rules)
	moduleJSON(t, "", "rules")
	moduleJSON(t, "", "try", "-n", "1000")
	for file, text := range files {
		for _, use := range strings.Split(text, "`vergo ")[1:] {
			name := strings.FieldsFunc(use, func(r rune) bool { return r == ' ' || r == '`' })[0]
			if moduleHelp[name] == "" && name != "help" && name != "model" {
				t.Errorf("%s names an unknown command, vergo %s", file, name)
			}
		}
	}
}

// The first proof should not have to wait for the library after vergo setup.
func TestSetupBuildsLibrary(t *testing.T) {
	if _, err := exec.LookPath("lean"); err != nil {
		t.Skip("Lean is not installed")
	}
	cache := t.TempDir()
	t.Setenv("XDG_CACHE_HOME", cache)
	if runtime.GOOS == "darwin" {
		t.Setenv("HOME", cache)
	}
	t.Chdir(t.TempDir())
	noLibrary(t)
	source := "theorem one : 1 = 1 := rfl\n"
	var top *proofLibrary
	fresh := func() {
		base := generatedLibrary("Base", func() string { return source })
		top = generatedLibrary("Top", func() string { return "import Base\ntheorem two : 1 = 1 := one\n" }, base)
	}
	setupLibraries = func(bool) libraries { return libraries{top} }
	messages := new(bytes.Buffer)
	old := setupStderr
	t.Cleanup(func() { setupStderr = old })
	setupStderr = messages
	setup := func(t *testing.T, want string, args ...string) {
		t.Helper()
		fresh()
		messages.Reset()
		var report setupReport
		if err := json.Unmarshal(moduleJSON(t, "", append([]string{"setup", "-guide=false"}, args...)...), &report); err != nil {
			t.Fatal(err)
		}
		got := ""
		if report.Library != nil {
			got = report.Library.Status
			if strings.Join(report.Library.Modules, ",") != "Base,Top" {
				t.Errorf("unexpected module plan: %+v", report.Library)
			}
			if (got == "built" || got == "failed") != (report.Library.BuildNS > 0) {
				t.Errorf("unexpected build timing: %+v", report.Library)
			}
		}
		if got != want {
			t.Errorf("library %q, want %q\n%s", got, want, messages)
		}
		if want == "built" && (report.Library.Elapsed <= 0 || !slices.Equal(report.Library.Misses, []string{"Base", "Top"})) {
			t.Errorf("cold build: %+v", report.Library)
		}
		if want == "present" && (report.Library.Elapsed != 0 || len(report.Library.Misses) != 0) {
			t.Errorf("warm build: %+v", report.Library)
		}
		if asked := strings.Contains(messages.String(), "Build Vergo's proof library"); asked != (want == "built" || want == "failed") {
			t.Errorf("the plan names the library: %v\n%s", asked, messages)
		}
	}
	setup(t, "", "-library=false")
	setup(t, "missing")
	setup(t, "built", "-yes")
	setup(t, "present", "-all-libraries")
	// Exercise the same demand loader that verify calls, with fresh graphs
	// so that only on-disk reuse can satisfy the second verification.
	verify := func(want ...string) {
		t.Helper()
		fresh()
		extra := generatedLibrary("Extra", func() string { return "import Base\ntheorem three : 1 = 1 := one\n" }, top.imports[0])
		build := libraryProgress.measure()
		c, err := (libraries{top, extra}).compile(t.Context())
		if err != nil {
			t.Fatal(err)
		}
		if got := build(); !slices.Equal(got.Misses, want) || (got.Elapsed > 0) != (len(want) > 0) {
			t.Fatalf("library build %+v, want %v", got, want)
		}
		if _, err := check.Compile(check.Module{Name: "Use", Source: "import Top\nimport Extra\nexample : 1 = 1 := three\n"}, c); err != nil {
			t.Fatal(err)
		}
	}
	verify("Extra")
	verify()
	t.Run("other Lean build", func(t *testing.T) {
		// Change just the build identity within the pinned Lean release.
		// Still compile and check every module with the real Lean binary.
		exe, err := exec.LookPath("lean")
		if err != nil {
			t.Fatal(err)
		}
		dir := t.TempDir()
		t.Setenv("ORIGINAL_LEAN", exe)
		t.Setenv("PATH", dir+string(os.PathListSeparator)+os.Getenv("PATH"))
		script := `#!/bin/sh
if [ "$1" = "--version" ]; then
	echo 'Lean (version ` + lean.Version + `, different build)'
	exit 0
fi
exec "$ORIGINAL_LEAN" "$@"
`
		if err := os.WriteFile(filepath.Join(dir, "lean"), []byte(script), 0755); err != nil {
			t.Fatal(err)
		}
		setup(t, "built", "-yes", "-all-libraries")
		setup(t, "present")
	})
	setup(t, "present")
	source = "theorem one : 1 = 1 := by rfl\n"
	setup(t, "built", "-yes") // another version of Vergo
	source = "theorem one : 1 = 2 := rfl\n"
	setup(t, "failed", "-yes")
	fresh()
	moduleJSON(t, "setup_failed", "setup", "-yes", "-guide=false", "-all-libraries")
}

func TestSetupAllLibraries(t *testing.T) {
	for _, flag := range []string{"-lean=false", "-library=false"} {
		moduleJSON(t, "invalid_arguments", "setup", "-all-libraries", flag)
	}
	l := &setupLibrary{Status: "present", Parts: 9}
	r := setupReport{Library: l}
	if s := r.doneLines(); !strings.Contains(s, "on demand") || !strings.Contains(s, "-all-libraries") {
		t.Fatal(s)
	}
	l.Full = true
	if s := r.doneLines(); !strings.Contains(s, "All 9") || strings.Contains(s, "on demand") {
		t.Fatal(s)
	}
}
