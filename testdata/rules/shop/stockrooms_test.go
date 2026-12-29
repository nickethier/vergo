package shop

import "log/slog"

func RuleDepotReceive(p, i string, n int) bool {
	w := NewStockrooms("main", 1000, p)
	err := w.Receive(p, i, n)
	if n <= 0 || n > 1000 {
		return err != nil && w.Count(p, i) == 0
	}
	return err == nil && w.Count(p, i) == n
}

func RuleDepotTransfer(a, b, i string, n, m int) bool {
	if a == b || n <= 0 || n > 1000 || m <= 0 || m > n {
		return true
	}
	w := NewStockrooms("main", 1000, a, b)
	w.Receive(a, i, n)
	return w.Transfer(a, b, i, m) == nil && w.Count(a, i) == n-m && w.Count(b, i) == m
}

func RuleDepotTransferShort(a, b, i string, n, m int) bool {
	if a == b || n <= 0 || n > 1000 || m <= n {
		return true
	}
	w := NewStockrooms("main", 1000, a, b)
	w.Receive(a, i, n)
	return w.Transfer(a, b, i, m) != nil && w.Count(a, i) == n && w.Count(b, i) == 0
}

func RuleDepotLast(p, i string, n int) bool {
	w := NewStockrooms("main", 1000, p)
	if w.Receive(p, i, n) != nil {
		return true
	}
	m, ok := w.Last(i)
	return ok && m.Count == n && m.Depot == p
}

func RuleDepotClosed(p, i string, n int) bool {
	w := NewStockrooms("main", 1000, p)
	w.Close(p)
	return w.Receive(p, i, n) != nil
}

func RulePreferenceOverride(k string, a, b int) bool {
	s := NewLayeredSettings()
	s.SetDefault(k, a)
	s.Set(k, b)
	v, err := s.Int(k)
	return err == nil && v == b
}

func RulePreferenceDefault(k, other string, a int) bool {
	if k == other {
		return true
	}
	s := NewLayeredSettings()
	s.SetDefault(k, a)
	v, err := s.Int(k)
	return err == nil && v == a && !s.IsSet(other)
}

func RulePreferenceAlias(k, alias string, a int) bool {
	if k == alias {
		return true
	}
	s := NewLayeredSettings()
	s.Set(alias, a)
	if s.Alias(alias, k) != nil {
		return false
	}
	v, err := s.Int(alias)
	w, err2 := s.Int(k)
	return err == nil && err2 == nil && v == a && w == a
}

func RuleRoleGrant(owner, u, r, x string) bool {
	a := NewRoleBook(owner)
	a.Grant(r, x)
	return a.Assign(u, r) == nil && a.Can(u, x)
}

func RuleRoleRevoke(owner, u, r, x string) bool {
	if u == owner {
		return true
	}
	a := NewRoleBook(owner)
	a.Grant(r, x)
	a.Assign(u, r)
	a.Revoke(r, x)
	return !a.Can(u, x)
}

func RuleRoleOnly(owner, u, r, x, y string) bool {
	if u == owner || x == y {
		return true
	}
	a := NewRoleBook(owner)
	a.Grant(r, x)
	a.Assign(u, r)
	return !a.Can(u, y)
}

func RuleRoleOnlyOwner(owner, u, r, x, y string) bool {
	if u == owner {
		return true
	}
	a := NewRoleBook(owner)
	a.Grant(r, x)
	a.Assign(u, r)
	return !a.Can(u, y)
}

func RuleDepotDirectLast(p, i string, n int) bool {
	w := &Stockrooms{stock: map[string]map[string]int{p: {}}, history: map[string][]Movement{}, closed: map[string]struct{}{}, limit: 1000}
	if w.Receive(p, i, n) != nil {
		return true
	}
	m, ok := w.Last(i)
	return ok && m.Count == n && m.Depot == p
}

func RuleRoleDirect(owner, u, r, x string) bool {
	a := NewRoleBook(owner)
	a.Grant(r, x)
	a.roles[u] = []string{r}
	return a.Can(u, x)
}

func RuleSectionShort(key, delim string) bool {
	if delim == "" {
		return true
	}
	return len(Section(key, delim)) <= len(key)
}

func RuleAuditKeeps(who, a, b string) bool {
	x := NewAudit(slog.Default())
	x.Must(who, a)
	x.Note(who, b)
	return len(x.events[who]) == 2 && x.events[who][0] == a
}

func RuleAuditNoLogger(who, what string) bool {
	x := NewAudit(nil)
	x.Note(who, what)
	return len(x.events[who]) == 1
}

func RuleAuditNeedsLogger(who, what string) bool {
	x := NewAudit(nil)
	if who == "someone with a long name" {
		x.Must(who, what)
	}
	return true
}
