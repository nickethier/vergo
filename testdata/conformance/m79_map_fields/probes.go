// Package config has structs with maps that the code only reads.
package config

type Limit struct {
	Max  int
	Hard bool
}

type Config struct {
	Name   string
	Labels map[string]string
	Limits map[string]Limit
}

// Dev is false for a config without labels.
func (c Config) Dev() bool { return c.Labels["env"] == "dev" }

func (c *Config) Team() string {
	if t, ok := c.Labels["team"]; ok {
		return t
	}
	return "none"
}

func (c *Config) Allows(name string, n int) bool {
	l, ok := c.Limits[name]
	return !ok || !l.Hard || n <= l.Max
}

func Unlabeled(c Config) bool { return len(c.Labels) == 0 }

// Rename writes another field and keeps the maps.
func (c *Config) Rename(name string) {
	if _, ok := c.Labels["frozen"]; !ok {
		c.Name = name
	}
}

// Load keeps a map from the caller.
func Load(env map[string]string) Config { return Config{Name: env["NAME"], Labels: env} }

// New fills its maps before the struct holds them.
func New(name, env string) *Config {
	return &Config{
		Name:   name,
		Labels: map[string]string{"env": "test", env: "dev"},
		Limits: map[string]Limit{"jobs": {Max: 4, Hard: true}},
	}
}

func NewDev(name, env string) bool { return New(name, env).Dev() }

func Jobs(name string, n int) bool { return New(name, "").Allows("jobs", n) }

func Loaded(env map[string]string) (string, bool) {
	c := Load(env)
	return c.Name, c.Dev()
}

// Nested reads a map two structs deep.
type Service struct {
	Port   int
	Config Config
}

func Nested(s Service, key string) (string, bool) {
	v, ok := s.Config.Labels[key]
	return v, ok
}

// Swap gives two structs each other's labels.
func Swap(a, b Config) (bool, bool) {
	a.Labels, b.Labels = b.Labels, a.Labels
	return a.Dev(), b.Dev()
}

// Missing looks up a key on every visit.
func (c *Config) Missing(keys []string) int {
	n := 0
	for _, k := range keys {
		if _, ok := c.Labels[k]; !ok {
			n++
		}
	}
	return n
}

// Renamed keeps names in a map of its own between two writes to c.
func Renamed(c Config, name, key string) (string, string) {
	c.Rename(name)
	names := map[string]string{"first": c.Name, key: name}
	c.Rename("last")
	names[c.Name] = "seen"
	return names["first"], c.Name
}

// Stage follows a pointer that may be nil.
func Stage(c *Config) string {
	if c == nil {
		return "none"
	}
	return c.Labels["env"]
}

type Site struct {
	Port   int
	Config *Config
}

func (s *Site) Stage() string {
	if s == nil {
		return ""
	}
	return Stage(s.Config)
}

func AnyDev(sites []*Site) bool {
	for _, s := range sites {
		if s.Stage() == "dev" {
			return true
		}
	}
	return false
}

func orNil(c *Config, keep bool) *Config {
	if keep {
		return c
	}
	return nil
}

// Staged fills a map before a pointer to its struct leaves the function.
func Staged(env string, keep bool) string {
	return Stage(orNil(&Config{Labels: map[string]string{"env": "prod", env: "dev"}}, keep))
}

// AllDev appends a struct with a map to a new slice.
func AllDev(old []Config, labels map[string]string) bool {
	all := append([]Config{}, old...)
	all = append(all, Config{Labels: labels})
	for _, c := range all {
		if !c.Dev() {
			return false
		}
	}
	return true
}
