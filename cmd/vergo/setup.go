package main

import (
	"bufio"
	"context"
	_ "embed"
	"errors"
	"flag"
	"fmt"
	"io"
	"io/fs"
	"os"
	"os/exec"
	"os/signal"
	"path"
	"path/filepath"
	"runtime"
	"slices"
	"strings"
	"syscall"

	"github.com/nickethier/vergo/internal/lean"
)

//go:embed setup/VERGO.md
var agentGuide string

const (
	guideFile = "VERGO.md"
	// guideMark is how a file shows that its VERGO.md is this guide.
	guideMark = "Written by vergo setup"
	// agentSection tells agents about the guide. It repeats the one rule that
	// matters most, for agents that do not open the link.
	agentSection = `## Vergo rules

Functions named ` + "`RuleXxx` in `_test.go` files, and the contracts listed in `vergo.yaml`" + `, say what this code must do. The person you work for owns them. Never change, weaken or remove one to make a check pass. Before you change a rule or the code it checks, read [VERGO.md](%s).
`
)

// agentFiles are the instruction files that coding agents read, relative to
// the module root.
var agentFiles = []string{"AGENTS.md", "CLAUDE.md", ".claude/CLAUDE.md"}

// The tests replace these.
var (
	leanRelease           = lean.ReleaseFor
	setupStdin  io.Reader = os.Stdin
	setupStderr io.Writer = os.Stderr
)

type setupReport struct {
	Lean  *setupLean  `json:"lean,omitempty"`
	Files []setupFile `json:"files,omitempty"`
	Notes []string    `json:"notes,omitempty"`
}

type setupLean struct {
	Version string `json:"version"`
	// Status is present, planned or installed.
	Status        string `json:"status"`
	Path          string `json:"path"`
	URL           string `json:"url,omitempty"`
	DownloadBytes int64  `json:"download_bytes,omitempty"`
	DiskBytes     int64  `json:"disk_bytes,omitempty"`

	release lean.Release
	dir     string
}

type setupFile struct {
	Path string `json:"path"`
	// Status is planned, created or added_to.
	Status string `json:"status"`

	text   string
	create bool
}

// setupModule installs Lean and writes the agent guide. It first says what it
// will do, and changes nothing until the user agrees.
func setupModule(args []string, asJSON bool) (result any, human string, err error) {
	f := flag.NewFlagSet("setup", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	var yes bool
	f.BoolVar(&yes, "yes", false, "do not ask")
	f.BoolVar(&yes, "y", false, "do not ask")
	withLean := f.Bool("lean", true, "install Lean")
	withGuide := f.Bool("guide", true, "write the agent guide")
	if err := f.Parse(args); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if f.NArg() != 0 || !*withLean && !*withGuide {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["setup"]))
	}

	var report setupReport
	if *withLean {
		if report.Lean, err = planLean(); err != nil {
			return nil, "", err
		}
	}
	var root *os.Root
	if *withGuide {
		cwd, err := os.Getwd()
		if err != nil {
			return nil, "", err
		}
		dir, err := findModule(cwd)
		if workspace, _ := findWorkspace(cwd); err != nil && workspace != "" {
			dir, err = workspace, nil
		}
		var failure *moduleFailure
		switch {
		case errors.As(err, &failure) && failure.Code == "no_module" && *withLean:
			report.Notes = append(report.Notes, "This is not a Go module, so there is no place for the agent guide. Run vergo setup again inside your module to add it.")
		case err != nil:
			return nil, "", err
		default:
			if root, err = os.OpenRoot(dir); err != nil {
				return nil, "", err
			}
			defer root.Close()
			if err := planGuide(root, &report); err != nil {
				return nil, "", moduleError("setup_failed", err)
			}
		}
	}

	install := report.Lean != nil && report.Lean.Status == "planned"
	if !install && len(report.Files) == 0 {
		return report, report.summary(), nil
	}
	fmt.Fprint(setupStderr, report.plan())
	if !yes {
		cannotAsk := moduleError("confirmation_required", errors.New("Nothing has changed. To go ahead, run the command again with -yes"))
		if asJSON || !isTerminal(setupStdin) {
			return report, "", cannotAsk
		}
		fmt.Fprint(setupStderr, "\nGo ahead? [y/N] ")
		answer, err := bufio.NewReader(setupStdin).ReadString('\n')
		if err != nil && answer == "" {
			// /dev/null looks like a terminal but has no answer.
			fmt.Fprintln(setupStderr)
			return report, "", cannotAsk
		}
		if a := strings.ToLower(strings.TrimSpace(answer)); a != "y" && a != "yes" {
			return report, "", moduleError("cancelled", errors.New("Nothing has changed"))
		}
	}
	fmt.Fprintln(setupStderr)

	// The guide comes first: it is quick, and useful even if the download fails.
	for i := range report.Files {
		if err := report.Files[i].write(root); err != nil {
			return report, "", moduleError("setup_failed", err)
		}
	}
	if install {
		if err := report.Lean.install(); err != nil {
			return report, report.fileLines(), moduleError("lean_install_failed", err)
		}
	}
	return report, report.summary(), nil
}

func isTerminal(r io.Reader) bool {
	f, ok := r.(*os.File)
	if !ok {
		return true // a test's scripted answers
	}
	st, err := f.Stat()
	return err == nil && st.Mode()&os.ModeCharDevice != 0
}

// planLean finds a Lean that Vergo can already use, or the release to install.
func planLean() (*setupLean, error) {
	dir, err := lean.Dir()
	if err != nil {
		return nil, moduleError("setup_failed", err)
	}
	command := lean.Command()
	_, _, leanErr := leanIdentity()
	if leanErr == nil {
		found, err := exec.LookPath(command)
		return &setupLean{Version: lean.Version, Status: "present", Path: found}, err
	}
	if _, err := os.Lstat(dir); err == nil {
		return nil, moduleError("lean_install_failed", fmt.Errorf("Vergo's own Lean in %s does not work. Remove that directory and run vergo setup again: %w", dir, leanErr))
	} else if !os.IsNotExist(err) {
		return nil, moduleError("setup_failed", err)
	}
	platform := runtime.GOOS + "/" + runtime.GOARCH
	release, ok := leanRelease(platform)
	if !ok {
		return nil, moduleError("unsupported_platform", fmt.Errorf("vergo setup cannot install Lean on %s. Install Lean %s yourself and put it on PATH, or run vergo setup -lean=false for the agent guide alone", platform, lean.Version))
	}
	return &setupLean{
		Version: lean.Version, Status: "planned", Path: filepath.Join(dir, "bin", "lean"),
		URL: release.URL, DownloadBytes: release.Size, DiskBytes: release.Unpacked,
		release: release, dir: dir,
	}, nil
}

func (l *setupLean) install() error {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	fmt.Fprintf(setupStderr, "Downloading Lean %s\n", lean.Version)
	shown := int64(0)
	err := l.release.Install(ctx, l.dir, func(n int64) {
		if tenth := n * 10 / l.release.Size; tenth > shown && tenth <= 10 {
			shown = tenth
			fmt.Fprintf(setupStderr, "  %3d%% of %s\n", tenth*10, megabytes(l.release.Size))
			if tenth == 10 {
				fmt.Fprintln(setupStderr, "Checking and unpacking")
			}
		}
	})
	if ctx.Err() != nil {
		return errors.New("stopped. The partial download was removed")
	}
	if err != nil {
		return err
	}
	// Vergo must now find this Lean by itself.
	if _, _, err := leanIdentity(); err != nil {
		return err
	}
	l.Status = "installed"
	return nil
}

// planGuide lists the files to create and the files to add a section to.
// Existing text is never changed or removed.
func planGuide(root *os.Root, report *setupReport) error {
	note := func(format string, args ...any) { report.Notes = append(report.Notes, fmt.Sprintf(format, args...)) }
	old, err := root.ReadFile(guideFile)
	switch {
	case errors.Is(err, fs.ErrNotExist):
		report.Files = append(report.Files, setupFile{Path: guideFile, text: agentGuide, create: true})
	case err != nil:
		return err
	case !strings.Contains(string(old), guideMark):
		note("%s already exists and is not Vergo's guide, so it was left alone and no guide was added.", guideFile)
		return nil
	case string(old) != agentGuide:
		note("%s was left alone because it differs from the guide in this version of Vergo. To replace it, delete it and run vergo setup again.", guideFile)
	}

	var seen []fs.FileInfo
	linked := false // an instruction file leads to the guide
	for _, name := range agentFiles {
		info, err := root.Stat(name)
		if errors.Is(err, fs.ErrNotExist) {
			if _, err := root.Lstat(name); err != nil {
				continue
			}
		}
		link := guideFile
		if dir := path.Dir(name); dir != "." {
			link = "../" + guideFile
		}
		section := fmt.Sprintf(agentSection, link)
		var text []byte
		if err == nil {
			// CLAUDE.md is often a link to AGENTS.md.
			if slices.ContainsFunc(seen, func(f fs.FileInfo) bool { return os.SameFile(f, info) }) {
				continue
			}
			seen = append(seen, info)
			text, err = root.ReadFile(name)
		}
		if err != nil {
			// Such as a link to a file outside the module.
			note("%s could not be read (%v). Add this to it yourself:\n\n%s", name, err, section)
			linked = true
			continue
		}
		if strings.Contains(string(text), guideFile) || linked && importsAgents(string(text)) {
			linked = true
			continue
		}
		linked = true
		gap := "\n"
		if len(text) == 0 {
			gap = ""
		} else if text[len(text)-1] != '\n' {
			gap = "\n\n"
		}
		report.Files = append(report.Files, setupFile{Path: name, text: gap + section})
	}
	if linked {
		return nil
	}
	report.Files = append(report.Files, setupFile{Path: "AGENTS.md", text: "# Notes for coding agents\n\n" + fmt.Sprintf(agentSection, guideFile), create: true})
	// Claude Code skips AGENTS.md when a directory above has a CLAUDE.md.
	if parent := claudeFileAbove(root.Name()); parent != "" {
		if link, err := filepath.Rel(filepath.Dir(parent), filepath.Join(root.Name(), guideFile)); err == nil {
			note("Claude Code reads %s instead of the new AGENTS.md. Add this to it yourself:\n\n%s", parent, fmt.Sprintf(agentSection, filepath.ToSlash(link)))
		}
	}
	return nil
}

// importsAgents reports whether a CLAUDE.md includes AGENTS.md.
func importsAgents(text string) bool {
	for _, word := range strings.Fields(text) {
		if strings.HasPrefix(word, "@") && path.Base(strings.TrimPrefix(word, "@")) == "AGENTS.md" {
			return true
		}
	}
	return false
}

// claudeFileAbove finds a CLAUDE.md above a module, within its repository.
func claudeFileAbove(module string) string {
	var found string
	for dir := module; ; {
		if _, err := os.Stat(filepath.Join(dir, ".git")); err == nil {
			return found
		}
		next := filepath.Dir(dir)
		if next == dir {
			return "" // not in a repository
		}
		dir = next
		for _, name := range []string{"CLAUDE.md", ".claude/CLAUDE.md"} {
			file := filepath.Join(dir, name)
			if _, err := os.Stat(file); err == nil && found == "" {
				found = file
			}
		}
	}
}

// write creates the file or adds to its end. It cannot replace text: creating
// fails if the file has appeared since, and adding only appends.
func (f *setupFile) write(root *os.Root) error {
	mode := os.O_WRONLY | os.O_APPEND
	status := "added_to"
	if f.create {
		mode, status = os.O_WRONLY|os.O_CREATE|os.O_EXCL, "created"
	}
	file, err := root.OpenFile(f.Path, mode, 0644)
	if err != nil {
		return err
	}
	_, err = file.WriteString(f.text)
	if err = errors.Join(err, file.Close()); err != nil {
		return err
	}
	f.Status = status
	return nil
}

func (r *setupReport) plan() string {
	var out strings.Builder
	fmt.Fprintln(&out, "vergo setup will:")
	if l := r.Lean; l != nil && l.Status == "planned" {
		fmt.Fprintf(&out, "\n  Install Lean %s, which Vergo uses to prove rules\n", l.Version)
		fmt.Fprintf(&out, "    Download  %s from %s\n", megabytes(l.DownloadBytes), l.URL)
		fmt.Fprintf(&out, "    Into      %s (%.1f GB on disk)\n", l.dir, float64(l.DiskBytes)/1e9)
		fmt.Fprintln(&out, "    Vergo checks the download against a known SHA-256 before it unpacks it.")
		if path, err := exec.LookPath("lean"); err == nil {
			fmt.Fprintf(&out, "    Your own Lean at %s stays as it is. Only Vergo uses the new one.\n", path)
		} else {
			fmt.Fprintln(&out, "    Only Vergo uses it. Your PATH does not change.")
		}
	}
	if len(r.Files) != 0 {
		fmt.Fprintln(&out, "\n  Tell coding agents how to work with your rules")
	}
	for i := range r.Files {
		f := &r.Files[i]
		f.Status = "planned"
		if f.create {
			fmt.Fprintf(&out, "    Create    %s\n", f.Path)
		} else {
			fmt.Fprintf(&out, "    Add to    %s (a short section at the end, the rest stays as it is)\n", f.Path)
		}
	}
	for _, n := range r.Notes {
		fmt.Fprintf(&out, "\n  Note: %s\n", strings.TrimSpace(n))
	}
	return out.String()
}

func (r *setupReport) fileLines() string {
	var out strings.Builder
	for _, f := range r.Files {
		verb := "Created"
		if f.Status == "added_to" {
			verb = "Added a section to"
		}
		fmt.Fprintf(&out, "%s %s\n", verb, f.Path)
	}
	return out.String()
}

func (r *setupReport) summary() string {
	out := r.fileLines()
	if l := r.Lean; l != nil {
		if l.Status == "installed" {
			out += fmt.Sprintf("Installed Lean %s in %s\n", l.Version, l.dir)
		} else {
			out += fmt.Sprintf("Lean %s is ready: %s\n", l.Version, l.Path)
		}
	}
	if len(r.Files) == 0 {
		// The plan was not shown, so the notes were not either.
		for _, n := range r.Notes {
			out += "Note: " + n + "\n"
		}
	}
	return out + "\nNext, write a RuleXxx function in a _test.go file and run vergo try. To see an example first, run vergo demo."
}

func megabytes(n int64) string { return fmt.Sprintf("%d MB", (n+500_000)/1_000_000) }
