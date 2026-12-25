package config

// Two structs, or a struct and a variable, can share a map. The model has no
// memory for them, so nothing may write to a map that a struct holds.

func (c *Config) Label(key, value string) { c.Labels[key] = value }

func (c *Config) Unlabel(key string) { delete(c.Labels, key) }

func Later(key string) bool {
	m := map[string]string{}
	c := Config{Labels: m}
	m[key] = "dev"
	return c.Dev()
}

func LaterInCall(key string) bool {
	m := map[string]string{}
	c := Load(m)
	m[key] = "dev"
	return c.Dev()
}

func LaterInLoop(keys []string) bool {
	m, last := map[string]string{}, false
	for _, k := range keys {
		m[k] = "dev"
		c := Config{Labels: m}
		last = c.Dev()
	}
	return last
}

func IsNil(c Config) bool { return c.Labels == nil }

func Total(c Config) int {
	total := 0
	for _, l := range c.Limits {
		total += l.Max
	}
	return total
}

type Tree struct{ Kids map[string]Tree }

func (t Tree) Leaf() bool { return len(t.Kids) == 0 }

type Lists struct{ Of map[string][]string }

func (l Lists) Has(key string) bool { return len(l.Of[key]) > 0 }

// Stamp writes to a map behind a pointer that may be nil.
func Stamp(c *Config) string {
	if c == nil {
		return ""
	}
	c.Labels["env"] = "dev"
	return Stage(c)
}

func LaterByPointer(keep bool) string {
	m := map[string]string{}
	c := orNil(&Config{Labels: m}, keep)
	m["env"] = "dev"
	return Stage(c)
}

func LaterInList(key string) bool {
	m := map[string]string{}
	all := append([]Config{}, Config{Labels: m})
	m[key] = "dev"
	return all[0].Dev()
}

// LabelInList writes to a map that two elements can share.
func LabelInList(all []Config) int {
	n := 0
	for _, c := range all {
		c.Labels["env"] = "dev"
		n += len(c.Labels)
	}
	return n
}
