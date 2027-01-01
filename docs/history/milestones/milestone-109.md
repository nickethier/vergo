# Milestone 109 — Lists, trees and recursion
Historical, not current behavior.

[Go functions](../../../testdata/conformance/m109_lists/probes.go) · [Rejected functions](../../../testdata/conformance/m109_lists/rejected.go) · [Contracts and proofs](../../../testdata/conformance/m109_lists/verify/) · [Conformance suite](../../../testdata/conformance/m109_lists/suite.yaml) · [Lists and trees](../../../internal/core/linked.go) · [Recursion](../../../internal/core/recursion.go) · [Differential test](../../../internal/core/linked_test.go)

```go
func (n *Node) Len() int {
	count := 0
	for ; n != nil; n = n.Next {
		count++
	}
	return count
}

func (t *Tree) Size() int {
	if t == nil {
		return 0
	}
	return 1 + t.Left.Size() + t.Right.Size()
}

func Fact(n int) int {
	if n <= 1 {
		return 1
	}
	return n * Fact(n-1)
}
```

Vergo rejected all three. A pointer that leads back to its own struct type had no model, and a function could call itself only as the last thing it does. It now accepts both.

## What the proofs establish

* **Size** is the number of nodes, for every tree with fewer than 2^31 of them.
* **Insert** returns a tree with the new key, all keys of the old tree and no others.
* **Append** returns the values of the first list, and then those of the second.

The contracts cover linux/386 and linux/amd64.

## The model

**Lists and trees.** A pointer to a node becomes a Lean type with two cases, and a node becomes a structure:

```lean
inductive TreePointer where
  | null
  | node (key : Int) (left : TreePointer) (right : TreePointer)
```

Reading `t.Left` through a nil pointer is a panic, as for [other pointers](milestone-73.md). Vergo uses this model only if it can describe the function in no other way, so no model of an earlier milestone changes.

**Recursion.** The model takes fuel. Each call of the function to itself gets one less than its caller, and a call without fuel is `exhausted`. More fuel never changes a result. The interpreter that checks the model has the same shape, and Lean proves that both agree by induction on the fuel.

## Why this is sound

* **Nothing changes a node that a pointer leads to.** The model is a copy of the list, so a later write would be missing in it. Vergo rejects every write after the address of the node was used. `n.Next = n` does both at once and is rejected too, so code cannot make a list without an end.
* **Input lists end.** Go code can pass a list that leads back to itself, and a walk along it never stops. A proof says nothing about such an input. The report states this assumption, with the limit on the number of nodes. The limit makes `Len` and `Size` fit an `int`, and no computer has memory for more nodes. A tree that uses the same part many times can have more ways to reach its nodes than nodes. Each way counts.
* **Recursion that does not end has no proof.** A proof must name an amount of fuel for each input. The report also states the assumption that the call stack is large enough, because Go stops a program that uses too much of it.
* **Pointers are not compared.** Two equal nodes can have different addresses, so Vergo rejects `a == b`.

Vergo's owner approved both assumptions. Reports show them only where a proof uses them.

## Automatic proofs

`vergo verify` proves rules such as these by itself:

```go
func RuleInsertContains(t *Tree, key int) bool { return t.Insert(key).Contains(key) }

func RuleReverseLen(n *Node) bool { return Reverse(n).Len() == n.Len() }

func RuleGCD(a, b int) bool { return a <= 0 || b < 0 || GCD(a, b) >= 1 }
```

It guesses facts about the result of each function, such as a lower bound, a link to the number of nodes, or an equation between two functions. It then proves them together by induction, on the list, the tree, the slice or the number that gets smaller. The [benchmark service](../../../testdata/rules/shop/waiting.go) has ten such rules. Vergo proves nine, and finds a failing input for the one that is false.

## Model boundary

| Probe | Use |
|---|---|
| Cycle, Ring | A list without an end |
| Late, ByCall | A write to a node after another one points to it |
| AppendHere, Build | A write at the end of a list |
| Same | A comparison of two pointers |
| Dir.Count | A slice of pointers to the same type |
| Choices | A function with a loop that calls itself |
| Drain | Recursion that writes to a slice |
| Left, Right | Two functions that call each other and then do more |
