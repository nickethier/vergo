// Command action turns the result of vergo verify into a GitHub job summary
// and annotations. The composite action in action.yml builds and runs it. It
// reads the event from the environment that GitHub sets and needs no token.
package main

import (
	"crypto/rand"
	"encoding/json"
	"errors"
	"flag"
	"fmt"
	"os"
	"path/filepath"

	"github.com/nickethier/vergo/internal/core"
	"github.com/nickethier/vergo/internal/try"
)

// response is the part of vergo verify --json that the summary uses.
type response struct {
	Result struct {
		Platform string                `json:"platform"`
		Rules    []rule                `json:"rules"`
		Errors   []core.DiscoveryIssue `json:"errors"`
	} `json:"result"`
	Error *struct {
		Code    string `json:"code"`
		Message string `json:"message"`
	} `json:"error"`
}

type rule struct {
	Package  string        `json:"package"`
	Name     string        `json:"name"`
	Location core.Location `json:"location"`
	Status   string        `json:"status"`
	Failure  *try.Failure  `json:"failure"`
	Reason   *struct {
		Message  string         `json:"message"`
		Location *core.Location `json:"location"`
	} `json:"reason"`
	Tried    int `json:"tried"`
	Early    int `json:"early_returns"`
	Warnings []struct {
		Message string `json:"message"`
	} `json:"warnings"`
	Assumptions []string `json:"assumptions"`
	Variables   []string `json:"package_variables"`
}

func main() {
	if err := run(); err != nil {
		fmt.Fprintln(os.Stderr, err)
		os.Exit(1)
	}
}

func run() error {
	file := flag.String("report", "", "output of vergo verify --json")
	allowUnproved := flag.Bool("allow-unproved", false, "pass when rules are not proved but none is broken")
	models := flag.String("models", "", "output of vergo verify --json --full for the Quint checks")
	list := flag.Bool("list-models", false, "print the names of the Quint checks in vergo.yaml, then exit")
	needsQuint := flag.Bool("needs-quint", false, "print whether a check in vergo.yaml uses Apalache, which needs Quint, then exit")
	flag.Parse()

	if *list || *needsQuint {
		cwd, err := os.Getwd()
		if err != nil {
			return err
		}
		root, err := moduleRoot(cwd)
		if err != nil {
			return nil // the check of the rules reports this
		}
		ids, apalache, err := modelTargets(root)
		if *needsQuint {
			fmt.Println(apalache)
			return err
		}
		for _, id := range ids {
			fmt.Println(id)
		}
		return err
	}

	var s summary
	s.allowUnproved = *allowUnproved
	data, err := os.ReadFile(*file)
	if err != nil {
		return err
	}
	if err := json.Unmarshal(data, &s.response); err != nil {
		s.crashed = true
	}
	cwd, err := os.Getwd()
	if err != nil {
		return err
	}
	root, err := moduleRoot(cwd)
	if err != nil {
		root = cwd // vergo has reported this
	}
	if *models != "" {
		if err := s.readModels(*models); err != nil {
			return err
		}
	} else if ids, _, err := modelTargets(root); err == nil {
		s.modelsSkipped = len(ids) != 0
	}
	s.compare(repository{root})
	if s.prefix == "" {
		// Without git, paths can still be found from the workspace.
		if rel, err := filepath.Rel(os.Getenv("GITHUB_WORKSPACE"), root); err == nil && filepath.IsLocal(rel) && rel != "." {
			s.prefix = filepath.ToSlash(rel) + "/"
		}
	}
	if repo, sha := os.Getenv("GITHUB_REPOSITORY"), os.Getenv("GITHUB_SHA"); repo != "" && sha != "" {
		s.files = os.Getenv("GITHUB_SERVER_URL") + "/" + repo + "/blob/" + sha + "/"
	}

	text := s.markdown()
	fmt.Print(s.annotations())
	fmt.Println(s.headline())
	if s.models != nil {
		fmt.Println(s.modelHeadline())
	}
	var errs []error
	errs = append(errs, appendTo("GITHUB_STEP_SUMMARY", text))
	end := rand.Text()
	errs = append(errs, appendTo("GITHUB_OUTPUT", fmt.Sprintf("summary<<%s\n%s\n%s\n", end, text, end)))
	if err := errors.Join(errs...); err != nil {
		return err
	}
	if !s.passed() {
		return errors.New("Vergo did not pass. The job summary has the details")
	}
	return nil
}

// compare finds the rules that the pull request changes. Outside a pull
// request there is nothing to compare with.
func (s *summary) compare(repo repository) {
	s.prefix, _ = repo.prefix()
	head, headErr := repo.rules("HEAD")
	s.sources = head
	if os.Getenv("GITHUB_EVENT_NAME") != "pull_request" {
		return
	}
	s.pullRequest = true
	if s.compareErr = headErr; headErr != nil {
		return
	}
	base, err := repo.base(os.Getenv("GITHUB_SHA"), os.Getenv("BASE_SHA"))
	if err != nil {
		s.compareErr = err
		return
	}
	if s.models != nil {
		// The rules below report a repository that cannot be compared.
		s.modelFiles, _ = repo.changedModelFiles(base)
	}
	before, err := repo.rules(base)
	if err != nil {
		s.compareErr = err
		return
	}
	s.changes = compareRules(before, head)
}

func appendTo(variable, text string) error {
	name := os.Getenv(variable)
	if name == "" {
		return nil
	}
	f, err := os.OpenFile(name, os.O_WRONLY|os.O_APPEND|os.O_CREATE, 0644)
	if err != nil {
		return err
	}
	_, err = f.WriteString(text)
	return errors.Join(err, f.Close())
}
