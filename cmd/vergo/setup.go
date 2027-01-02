package main

import (
	"bufio"
	"context"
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
	"time"

	"github.com/nickethier/vergo/internal/check"
	"github.com/nickethier/vergo/internal/lean"
	"github.com/nickethier/vergo/internal/quint/release"
	"github.com/nickethier/vergo/pkg/shared/quint"
	"github.com/nickethier/vergo/skills"
)

const (
	// Most agents look for skills in skillDir. Claude Code looks in
	// claudeSkill, which is a link to it.
	skillDir    = ".agents/skills/vergo"
	claudeSkill = ".claude/skills/vergo"
	// Up to v0.2.0, setup wrote a guide instead of the skill. guideMark tells
	// it from a file that someone else gave the same name.
	oldGuide  = "VERGO.md"
	guideMark = "Written by vergo setup"
	// agentSection tells agents about the skill. It repeats the one rule that
	// matters most, for agents that neither load skills nor open the link.
	agentSection = `## Vergo rules

Functions named ` + "`RuleXxx` in `_test.go` files, and the contracts and models listed in `vergo.yaml`" + `, say what this code must do. The person you work for owns them. Never change, weaken or remove one to make a check pass. Before you change a rule or the code it checks, read the [vergo skill](%s).
`
)

// agentFiles are the instruction files that coding agents read, relative to
// the module root.
var agentFiles = []string{"AGENTS.md", "CLAUDE.md", ".claude/CLAUDE.md"}

// The tests replace these.
var (
	leanRelease              = lean.ReleaseFor
	quintRelease             = release.For
	gointRelease             = release.GointFor
	setupStdin     io.Reader = os.Stdin
	setupStderr    io.Writer = os.Stderr
	setupLibraries           = func(full bool) libraries {
		if full {
			return allLibraries()
		}
		return append(libraries{loopNeeds{}.module()}, moduleLibraries()...)
	}
)

type setupReport struct {
	Lean  *setupLean  `json:"lean,omitempty"`
	Quint *setupQuint `json:"quint,omitempty"`
	// Goint comes along with Quint.
	Goint *setupGoint `json:"goint,omitempty"`
	// Library is left out if Lean is, or if nobody wants the library.
	Library *setupLibrary `json:"proof_library,omitempty"`
	Files   []setupFile   `json:"files,omitempty"`
	Notes   []string      `json:"notes,omitempty"`
}

type setupTool struct {
	Version string `json:"version"`
	// Status is present, planned or installed.
	Status        string `json:"status"`
	Path          string `json:"path"`
	URL           string `json:"url,omitempty"`
	DownloadBytes int64  `json:"download_bytes,omitempty"`
	DiskBytes     int64  `json:"disk_bytes,omitempty"`

	dir string
}

type setupLean struct {
	setupTool
	release lean.Release
}

type setupQuint struct {
	setupTool
	EvaluatorURL string `json:"evaluator_url,omitempty"`

	release release.Release
}

type setupGoint struct {
	setupTool
	release release.Goint
}

// setupLibrary describes the selected parts, including transitive imports.
type setupLibrary struct {
	libraryBuild
	// Status is present, planned, built, failed or missing.
	Status string `json:"status"`
	Path   string `json:"path"`

	Modules []string `json:"modules"`
	BuildNS int64    `json:"build_ns,omitempty"`

	Full  bool `json:"full"`
	Parts int  `json:"parts"`
	parts libraries
}

type setupFile struct {
	Path string `json:"path"`
	// Status is planned, created or added_to.
	Status string `json:"status"`

	text   string
	create bool
	link   string // the target, if this is a symbolic link
}

// setupModule installs Lean and Quint and writes the agent skill. It first says
// what it will do, and changes nothing until the user agrees.
func setupModule(args []string, asJSON bool) (result any, human string, err error) {
	f := flag.NewFlagSet("setup", flag.ContinueOnError)
	f.SetOutput(io.Discard)
	var yes bool
	f.BoolVar(&yes, "yes", false, "do not ask")
	f.BoolVar(&yes, "y", false, "do not ask")
	withLean := f.Bool("lean", true, "install Lean")
	withQuint := f.Bool("quint", false, "install Quint")
	withGuide := f.Bool("guide", true, "write the skill for coding agents")
	withLibrary := f.Bool("library", true, "build the proof library")
	full := f.Bool("all-libraries", false, "prebuild all proof library variants")
	if err := f.Parse(args); err != nil {
		return nil, "", moduleError("invalid_arguments", err)
	}
	if *full && (!*withLean || !*withLibrary) {
		return nil, "", moduleError("invalid_arguments", errors.New("-all-libraries requires Lean and the proof library"))
	}
	if f.NArg() != 0 || !*withLean && !*withQuint && !*withGuide {
		return nil, "", moduleError("invalid_arguments", errors.New(moduleHelp["setup"]))
	}

	var report setupReport
	if *withLean {
		if report.Lean, err = planLean(); err != nil {
			return nil, "", err
		}
		if *withLibrary {
			report.Library = planLibrary(report.Lean, *full)
			if *full && report.Library == nil {
				return nil, "", moduleError("setup_failed", errors.New("no user cache directory for the proof library"))
			}
		}
	}
	if *withQuint {
		if err := planQuint(&report); err != nil {
			return nil, "", err
		}
		if err := planGoint(&report); err != nil {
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
		case errors.As(err, &failure) && failure.Code == "no_module" && (*withLean || *withQuint):
			report.Notes = append(report.Notes, "This is not a Go module, so there is no place for the agent skill. Run vergo setup again inside your module to add it.")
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

	installLean := report.Lean != nil && report.Lean.Status == "planned"
	installQuint := report.Quint != nil && report.Quint.Status == "planned"
	installGoint := report.Goint != nil && report.Goint.Status == "planned"
	buildLibrary := report.Library != nil && report.Library.Status == "planned"
	if !installLean && !installQuint && !installGoint && !buildLibrary && len(report.Files) == 0 {
		return report, report.summary(), nil
	}
	if !yes && !*full && !installLean && !installQuint && !installGoint && len(report.Files) == 0 && (asJSON || !isTerminal(setupStdin)) {
		// Everything else is in place, and vergo verify builds the library too, so
		// this is no reason to fail.
		report.Library.Status = "missing"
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

	// The skill comes first: it is quick, and useful even if the download fails.
	for i := range report.Files {
		if err := report.Files[i].write(root); err != nil {
			return report, "", moduleError("setup_failed", err)
		}
	}
	if installLean {
		if err := report.Lean.install(); err != nil {
			return report, report.fileLines(), moduleError("lean_install_failed", err)
		}
	}
	if installQuint {
		if err := report.Quint.install(); err != nil {
			return report, report.doneLines(), moduleError("quint_install_failed", err)
		}
	}
	if installGoint {
		if err := report.Goint.install(); err != nil {
			return report, report.doneLines(), moduleError("goint_install_failed", err)
		}
	}
	// The library is last, because everything works without it.
	if buildLibrary {
		if err := report.Library.build(); err != nil {
			return report, report.doneLines(), moduleError("setup_failed", err)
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
		return &setupLean{setupTool: setupTool{Version: lean.Version, Status: "present", Path: found}}, err
	}
	if _, err := os.Lstat(dir); err == nil {
		return nil, moduleError("lean_install_failed", fmt.Errorf("Vergo's own Lean in %s does not work. Remove that directory and run vergo setup again: %w", dir, leanErr))
	} else if !os.IsNotExist(err) {
		return nil, moduleError("setup_failed", err)
	}
	platform := runtime.GOOS + "/" + runtime.GOARCH
	release, ok := leanRelease(platform)
	if !ok {
		return nil, moduleError("unsupported_platform", fmt.Errorf("vergo setup cannot install Lean on %s. Install Lean %s yourself and put it on PATH, or run vergo setup -lean=false for the agent skill alone", platform, lean.Version))
	}
	return &setupLean{release: release, setupTool: setupTool{
		Version: lean.Version, Status: "planned", Path: filepath.Join(dir, "bin", "lean"),
		URL: release.URL, DownloadBytes: release.Size, DiskBytes: release.Unpacked, dir: dir,
	}}, nil
}

func (l *setupLean) install() error {
	err := l.download("Lean", func(ctx context.Context, progress func(int64)) error {
		return l.release.Install(ctx, l.dir, progress)
	})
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

// planLibrary finds out whether the library is there already. It is nil if there
// is no place to keep one.
func planLibrary(l *setupLean, full bool) *setupLibrary {
	parts := setupLibraries(full)
	dir, err := check.CacheDir()
	if err != nil || len(parts) == 0 {
		return nil
	}
	out := &setupLibrary{Status: "planned", Path: dir, Full: full, parts: parts}
	for _, part := range parts.all() {
		out.Parts++
		out.Modules = append(out.Modules, part.name)
	}
	slices.Sort(out.Modules)
	out.Modules = slices.Compact(out.Modules)
	if l.Status == "present" && parts.kept() {
		out.Status = "present"
	}
	return out
}

// Default setup lets verify retry a failed build. An explicit full build
// must leave a usable cache for the next process.
func (l *setupLibrary) build() error {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	build := libraryProgress.measure()
	fmt.Fprintln(setupStderr, "Building the proof library")
	shown := ""
	show := func() {
		if status := libraryProgress.status(); status != "" && status != shown {
			shown = status
			fmt.Fprintf(setupStderr, "  %s\n", status)
		}
	}
	done := make(chan error)
	go func() {
		start := time.Now()
		_, err := l.parts.compile(ctx)
		l.BuildNS = time.Since(start).Nanoseconds()
		done <- err
	}()
	tick := time.NewTicker(time.Second)
	defer tick.Stop()
	for {
		select {
		case <-tick.C:
			show()
		case err := <-done:
			l.libraryBuild = build()
			if l.Full && err == nil && !l.parts.kept() {
				err = errors.New("could not read back all proof library parts from the cache")
			}
			switch {
			case ctx.Err() != nil:
				return errors.New("stopped. The proof library is not finished, and vergo verify will build the rest")
			case err != nil:
				l.Status = "failed"
				if l.Full {
					return fmt.Errorf("build full proof library: %w", err)
				}
				fmt.Fprintf(setupStderr, "The proof library could not be built: %s\n", shorten(err.Error()))
			default:
				l.Status = "built"
			}
			return nil
		}
	}
}

// download runs an install that can be interrupted, and shows its progress.
func (t *setupTool) download(name string, install func(context.Context, func(int64)) error) error {
	ctx, stop := signal.NotifyContext(context.Background(), os.Interrupt, syscall.SIGTERM)
	defer stop()
	fmt.Fprintf(setupStderr, "Downloading %s %s\n", name, t.Version)
	shown := int64(0)
	err := install(ctx, func(n int64) {
		if tenth := n * 10 / t.DownloadBytes; tenth > shown && tenth <= 10 {
			shown = tenth
			fmt.Fprintf(setupStderr, "  %3d%% of %s\n", tenth*10, megabytes(t.DownloadBytes))
			if tenth == 10 {
				fmt.Fprintln(setupStderr, "Checking and unpacking")
			}
		}
	})
	if ctx.Err() != nil {
		return errors.New("stopped. The partial download was removed")
	}
	return err
}

// planQuint finds a Quint that Vergo can already use, or the release to install.
func planQuint(report *setupReport) error {
	dir, err := quint.Bundled()
	if err != nil {
		return moduleError("setup_failed", err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	bin := quint.BundledRunner(dir).Bin
	runner, err := quint.Resolve()
	if err == nil && runner.Bin != bin {
		var version string
		if version, err = runner.Version(ctx); err == nil {
			report.Quint = &setupQuint{setupTool: setupTool{Version: version, Status: "present", Path: runner.Bin}}
			return nil
		}
	}
	if err != nil && !errors.Is(err, exec.ErrNotFound) {
		if override := os.Getenv("VERGO_QUINT_BIN"); override != "" && override != bin {
			return moduleError("quint_install_failed", fmt.Errorf("VERGO_QUINT_BIN selects %s, which does not work. Unset it and run vergo setup -quint again: %w", override, err))
		}
		if runner != nil {
			why := strings.Join(strings.Fields(err.Error()), " ")
			report.Notes = append(report.Notes, fmt.Sprintf("Vergo runs the quint on PATH first, and %s does not work with it (%.300s). It stays as it is. To use Vergo's own copy instead, set VERGO_QUINT_BIN=%s", runner.Bin, why, bin))
		}
	}
	if _, err := os.Lstat(dir); err == nil {
		if err := release.Check(ctx, dir); err != nil {
			return moduleError("quint_install_failed", fmt.Errorf("Vergo's own Quint in %s does not work. Remove that directory and run vergo setup -quint again: %w", dir, err))
		}
		report.Quint = &setupQuint{setupTool: setupTool{Version: quint.BundledVersion, Status: "present", Path: bin}}
		return nil
	} else if !os.IsNotExist(err) {
		return moduleError("setup_failed", err)
	}
	platform := runtime.GOOS + "/" + runtime.GOARCH
	r, ok := quintRelease(platform)
	if !ok {
		return moduleError("unsupported_platform", fmt.Errorf("vergo setup cannot install Quint on %s. Install Node and run npm install -g @informalsystems/quint@%s yourself", platform, quint.BundledVersion))
	}
	report.Quint = &setupQuint{release: r, EvaluatorURL: r.Evaluator.URL, setupTool: setupTool{
		Version: quint.BundledVersion, Status: "planned", Path: bin,
		URL: r.CLI.URL, DownloadBytes: r.Size(), DiskBytes: r.Unpacked, dir: dir,
	}}
	return nil
}

func (q *setupQuint) install() error {
	err := q.download("Quint", func(ctx context.Context, progress func(int64)) error {
		return q.release.Install(ctx, q.dir, progress)
	})
	if err == nil {
		q.Status = "installed"
	}
	return err
}

// planGoint finds a goint that Vergo can already use, or the release to install.
func planGoint(report *setupReport) error {
	dir, err := quint.BundledGoint()
	if err != nil {
		return moduleError("setup_failed", err)
	}
	ctx, cancel := context.WithTimeout(context.Background(), 30*time.Second)
	defer cancel()
	g, err := quint.ResolveGoint()
	if err == nil {
		if _, err = g.Version(ctx); err == nil {
			report.Goint = &setupGoint{setupTool: setupTool{Version: quint.GointVersion, Status: "present", Path: g.Bin}}
			return nil
		}
	}
	if override := os.Getenv("VERGO_GOINT_BIN"); override != "" {
		return moduleError("goint_install_failed", fmt.Errorf("VERGO_GOINT_BIN selects %s, which does not work. Unset it and run vergo setup -quint again: %w", override, err))
	}
	if _, statErr := os.Lstat(dir); statErr == nil {
		return moduleError("goint_install_failed", fmt.Errorf("Vergo's own goint in %s does not work. Remove that directory and run vergo setup -quint again: %w", dir, err))
	} else if !os.IsNotExist(statErr) {
		return moduleError("setup_failed", statErr)
	}
	// What is on PATH, if anything, is another version. Vergo prefers its own.
	platform := runtime.GOOS + "/" + runtime.GOARCH
	r, ok := gointRelease(platform)
	if !ok {
		return moduleError("unsupported_platform", fmt.Errorf("vergo setup cannot install goint on %s. Install it yourself with go install github.com/ymmt2005/goint/cmd/goint@v%s and put it on PATH", platform, quint.GointVersion))
	}
	report.Goint = &setupGoint{release: r, setupTool: setupTool{
		Version: quint.GointVersion, Status: "planned", Path: quint.BundledGointRunner(dir).Bin,
		URL: r.URL, DownloadBytes: r.Size, DiskBytes: r.Unpacked, dir: dir,
	}}
	return nil
}

func (g *setupGoint) install() error {
	err := g.download("goint", func(ctx context.Context, progress func(int64)) error {
		return g.release.Install(ctx, g.dir, progress)
	})
	if err == nil {
		g.Status = "installed"
	}
	return err
}

// planGuide lists the files to create and the files to add a section to.
// Existing text is never changed or removed.
func planGuide(root *os.Root, report *setupReport) error {
	note := func(format string, args ...any) { report.Notes = append(report.Notes, fmt.Sprintf(format, args...)) }
	if err := planSkill(root, report, note); err != nil {
		return err
	}
	guide, err := root.ReadFile(oldGuide)
	hasGuide := err == nil && strings.Contains(string(guide), guideMark)
	if hasGuide {
		note("%s is the guide of an older Vergo. The skill in %s replaces it. Delete %s, delete the \"Vergo rules\" section that links to it from your AGENTS.md or CLAUDE.md, and run vergo setup again to add the new section.", oldGuide, skillDir, oldGuide)
	}

	var seen []fs.FileInfo
	linked := false // an instruction file leads to the skill
	for _, name := range agentFiles {
		info, err := root.Stat(name)
		if errors.Is(err, fs.ErrNotExist) {
			if _, err := root.Lstat(name); err != nil {
				continue
			}
		}
		link := skillDir + "/SKILL.md"
		if path.Dir(name) != "." {
			link = "../" + link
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
		if strings.Contains(string(text), skillDir) || hasGuide && strings.Contains(string(text), oldGuide) || linked && importsAgents(string(text)) {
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
	report.Files = append(report.Files, setupFile{Path: "AGENTS.md", text: "# Notes for coding agents\n\n" + fmt.Sprintf(agentSection, skillDir+"/SKILL.md"), create: true})
	// Claude Code skips AGENTS.md when a directory above has a CLAUDE.md.
	if parent := claudeFileAbove(root.Name()); parent != "" {
		if link, err := filepath.Rel(filepath.Dir(parent), filepath.Join(root.Name(), skillDir, "SKILL.md")); err == nil {
			note("Claude Code reads %s instead of the new AGENTS.md. Add this to it yourself:\n\n%s", parent, fmt.Sprintf(agentSection, filepath.ToSlash(link)))
		}
	}
	return nil
}

// planSkill lists the files of the skill, and the link that Claude Code needs.
// It leaves a skill that is already there alone.
func planSkill(root *os.Root, report *setupReport, note func(string, ...any)) error {
	_, err := root.Lstat(skillDir)
	installed := err == nil
	if err != nil && !errors.Is(err, fs.ErrNotExist) {
		return err
	}
	same := true
	err = fs.WalkDir(skills.Files, "vergo", func(name string, d fs.DirEntry, err error) error {
		if err != nil || d.IsDir() {
			return err
		}
		text, err := skills.Files.ReadFile(name)
		if err != nil {
			return err
		}
		file := path.Join(path.Dir(skillDir), name)
		if installed {
			old, err := root.ReadFile(file)
			same = same && err == nil && string(old) == string(text)
			return nil
		}
		report.Files = append(report.Files, setupFile{Path: file, text: string(text), create: true})
		return nil
	})
	if err != nil {
		return err
	}
	if !same {
		note("%s was left alone because it differs from the skill in this version of Vergo. To replace it, delete that directory and run vergo setup again.", skillDir)
	}

	if _, err := root.Lstat(claudeSkill); err == nil {
		return nil
	} else if !errors.Is(err, fs.ErrNotExist) {
		note("%s could not be read (%v), so Claude Code may not find the skill in %s.", claudeSkill, err, skillDir)
		return nil
	}
	// Some projects link one directory of skills to the other.
	agents, err1 := root.Stat(path.Dir(skillDir))
	claude, err2 := root.Stat(path.Dir(claudeSkill))
	if err1 == nil && err2 == nil && os.SameFile(agents, claude) {
		return nil
	}
	report.Files = append(report.Files, setupFile{Path: claudeSkill, link: "../../" + skillDir, create: true})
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
	if f.create {
		if err := root.MkdirAll(path.Dir(f.Path), 0755); err != nil {
			return err
		}
	}
	if f.link != "" {
		if err := root.Symlink(f.link, f.Path); err != nil {
			return err
		}
		f.Status = "created"
		return nil
	}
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
	if l := r.Library; l != nil && l.Status == "planned" {
		fmt.Fprintf(&out, "\n  Build Vergo's proof library with Lean (%d parts, reusing cached parts)\n", l.Parts)
		fmt.Fprintf(&out, "    Into      %s\n", l.Path)
		if l.Full {
			fmt.Fprintln(&out, "    All variants can take many minutes to build.")
		} else {
			fmt.Fprintln(&out, "    Prepare common loop proofs and parts inferred from this module's rules.")
		}
	}
	if q := r.Quint; q != nil && q.Status == "planned" {
		fmt.Fprintf(&out, "\n  Install Quint %s, which Vergo uses to test Go code against a model\n", q.Version)
		fmt.Fprintf(&out, "    Download  %s from %s\n", megabytes(q.release.CLI.Size), q.URL)
		fmt.Fprintf(&out, "              %s from %s\n", megabytes(q.release.Evaluator.Size), q.EvaluatorURL)
		fmt.Fprintf(&out, "    Into      %s (%s on disk)\n", q.dir, megabytes(q.DiskBytes))
		fmt.Fprintln(&out, "    Vergo checks both files against a known SHA-256 before it runs them.")
		fmt.Fprintln(&out, "    Only Vergo uses it. Your PATH and ~/.quint do not change.")
	}
	if g := r.Goint; g != nil && g.Status == "planned" {
		fmt.Fprintf(&out, "\n  Install goint %s, which Vergo uses to try every run of a model up to a bound\n", g.Version)
		fmt.Fprintf(&out, "    Download  %s from %s\n", megabytes(g.DownloadBytes), g.URL)
		fmt.Fprintf(&out, "    Into      %s (%s on disk)\n", g.dir, megabytes(g.DiskBytes))
		fmt.Fprintln(&out, "    Vergo checks it against a known SHA-256 before it unpacks it. Only Vergo uses it.")
	}
	if len(r.Files) != 0 {
		fmt.Fprintln(&out, "\n  Tell coding agents how to work with your rules")
	}
	for i := range r.Files {
		f := &r.Files[i]
		f.Status = "planned"
		if f.link != "" {
			fmt.Fprintf(&out, "    Create    %s (a link to the skill, for Claude Code)\n", f.Path)
		} else if f.create {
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

// doneLines says what is in place, also when a later step has failed.
func (r *setupReport) doneLines() string {
	out := r.fileLines()
	line := func(name string, t setupTool) {
		switch t.Status {
		case "installed":
			out += fmt.Sprintf("Installed %s %s in %s\n", name, t.Version, t.dir)
		case "present":
			out += fmt.Sprintf("%s %s is ready: %s\n", name, t.Version, t.Path)
		}
	}
	if r.Lean != nil {
		line("Lean", r.Lean.setupTool)
	}
	if l := r.Library; l != nil {
		switch l.Status {
		case "built":
			out += fmt.Sprintf("Built the proof library in %s (%s)\n", l.Path, time.Duration(l.BuildNS).Round(time.Millisecond))
		case "missing":
			out += "The proof library is not built yet. To build it now instead of with the first proof, run vergo setup -yes.\n"
		case "failed":
			out += "Did not build the proof library. vergo verify will try again when a rule needs it.\n"
		}
		if l.Status == "built" || l.Status == "present" {
			out += "Prepared modules: " + strings.Join(l.Modules, ", ") + "\n"
			if l.Full {
				out += fmt.Sprintf("All %d proof library parts are cached.\n", l.Parts)
			} else {
				out += fmt.Sprintf("Selected %d proof library parts for common loops and this module. Other parts, including variants for text, sorting and floats, build on demand.\n", l.Parts)
				out += "To warm every variant for CI, run vergo setup -yes -guide=false -all-libraries.\n"
			}
		}
	} else if r.Lean != nil {
		out += "Verification builds missing proof library parts on demand. To prebuild them, run vergo setup -yes -guide=false -all-libraries.\n"
	}
	if r.Quint != nil {
		line("Quint", r.Quint.setupTool)
	}
	if r.Goint != nil {
		line("goint", r.Goint.setupTool)
	}
	return out
}

func (r *setupReport) summary() string {
	out := r.doneLines()
	if len(r.Files) == 0 {
		// The plan was not shown, so the notes were not either.
		for _, n := range r.Notes {
			out += "Note: " + n + "\n"
		}
	}
	if r.Lean != nil || r.Quint == nil {
		out += "\nNext, write a RuleXxx function in a _test.go file and run vergo try. To see an example first, clone the Vergo repository and run vergo verify ./... in examples/rules/refund."
	}
	if r.Quint != nil {
		out += "\nTo test Go code against a Quint model, clone the Vergo repository and run vergo verify in examples/models/deadline. To connect a model you already have, see vergo help connect."
	}
	return out
}

func megabytes(n int64) string { return fmt.Sprintf("%d MB", (n+500_000)/1_000_000) }
