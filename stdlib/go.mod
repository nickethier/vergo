// This module holds proofs about Go's own library, and almost no Go code. It is
// a separate one so that vergo verify checks the proofs next to it, and so that
// programs that use Vergo's packages do not download them.
module github.com/nickethier/vergo/stdlib

go 1.26.0
