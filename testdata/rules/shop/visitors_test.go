package shop

import "context"

// oneVisitor is a store that gives the same answer to every search.
type oneVisitor struct {
	language string
	found    bool
}

func (o *oneVisitor) Find(string) (map[string]any, bool, error) {
	return map[string]any{"language": o.language}, o.found, nil
}

func visit(language string, found bool, token string) (*Visitors, context.Context) {
	vs := NewVisitors(&oneVisitor{language, found})
	ctx, _ := vs.Load(context.Background(), token)
	return vs, ctx
}

func RuleVisitorReadsBack(language, name, value string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Put(ctx, name, value)
	return vs.Text(ctx, name) == value && vs.Changed(ctx)
}

func RuleVisitorKeepsOthers(language, name, value string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Put(ctx, name, value)
	return name == "language" || vs.Text(ctx, "language") == language
}

func RuleVisitorForgets(language, name string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Forget(ctx, name)
	return vs.Text(ctx, name) == "" && vs.Changed(ctx) == (name == "language")
}

func RuleVisitorUnknownToken(language, token string, found bool) bool {
	vs, ctx := visit(language, found, token)
	return vs.Token(ctx) == "" || found
}

func RuleVisitorNumberIsNoText(name string, n int) bool {
	vs, ctx := visit("", false, "")
	vs.Put(ctx, name, n)
	return vs.Text(ctx, name) == ""
}

func RuleVisitorLoadsOnce(language, name, value string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Put(ctx, name, value)
	again, err := vs.Load(ctx, "other")
	return err == nil && vs.Text(again, name) == value && vs.Token(again) == "t"
}

// This is false for the name "language".
func RuleVisitorKeepsLanguage(language, name, value string) bool {
	vs, ctx := visit(language, true, "t")
	vs.Put(ctx, name, value)
	return vs.Text(ctx, "language") == language
}
