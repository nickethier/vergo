# Milestone 130 — Error messages, nil lists and more error variables
Historical, not current behavior.

[Messages](../../../internal/core/error_texts.go) · [Nil lists](../../../internal/core/nil_lists.go) · [Variables](../../../internal/core/foreign_writes.go) · [Rules](../../../testdata/rules/shop/interests_test.go) · [Guide](../../modules.md#read-the-message-of-an-error)

Somebody tried Vergo on a library and met three things that ordinary Go code does and Vergo refused: a rule about the message of an error, a comparison of a map with nil, and an error variable that belongs to another package. All three have a model now.

```go
func (p Interests) Apply(c InterestsChange) (Interests, error) {
	if c.Name == "" && c.Topics == nil && c.Limits == nil {
		return p, ErrNoChange
	}
	…
	if c.Topics != nil {
		next.Topics = c.Topics
	}
	…
}

func RuleNoTopicsReplaceTopics(p Interests) bool {
	next, err := p.Apply(InterestsChange{Topics: []string{}})
	return err == nil && next.Topics != nil && len(next.Topics) == 0
}
```

## The message of an error

Vergo models an error as its answers to the questions that the code asks ([milestone 100](milestone-100.md)). The message is one more answer, which a model has only if the code needs it. So the models of other functions are the same as before.

- **`errors.New`** needs no assumption. Vergo compares Go's source of the function and its type with the code that it knows.
- **`fmt.Errorf`** works with a constant format. A new named assumption says that the message is what `fmt.Sprintf` writes, with `%w` in place of `%v`, and that an error among the arguments is written as its message. Tests compare this with real Go. Reports name it only where a proof uses it.
- **Types of the checked code** run their own `Error` method.
- **Other errors** can have any message. The assumption `trusted_errors` now also covers code that calls `Error` itself: such a method returns, changes nothing and always gives the same text.

## Nil and empty

A slice or a map is a list in the model, which does not say whether it is nil. If the code compares one with nil, Vergo follows the value backwards to the parameters, results and struct fields that it can come from. Each of these gets a pair in place of the list: whether it was made, and its items. A list with items is never nil, whatever the first part says, so every value of the pair means something.

Inside a function each path knows whether a value is nil, or does not know. Vergo refuses the code where it would need to know and does not. If it forgets one of the places, the types in the model do not fit and the check of the model rejects it.

Vergo tries this only for a function that has no other model. Lean contracts cannot use such a function yet, so write a rule in Go.

These are easy to get wrong, and the tests have all of them: `xs[:0]` of nil is nil, but of an empty list it is not. `append` of nothing to nil stays nil. `slices.Clone` and `maps.Clone` keep nil. A conversion such as `[]byte("")` never gives nil. A loop that never appends leaves its result nil.

## Error variables of other packages

A package variable can be set once by an `init` function, as in `func init() { Error = inner.Error }`, if that always runs. Vergo now also looks for code that changes a variable in every package that it has loaded, and not only in the package of the variable. If it finds a change, it names the package.

## Checks

`internal/hunt` compares the models with compiled Go, on 386 and amd64. It has a package for each of the first two parts, with about 100 functions, and random functions now mix messages and nil with the other features. No accepted function gave a wrong result.

## Limits

- The message of an error that `strconv` makes, and `%w` with a value of your own type.
- Nil for a list that code from outside returns directly, and for lists inside lists and maps.
- A loop variable that can be nil or empty, depending on the pass.
