// This module helps tests compare Go code with a Quint model and holds the markers
// for contracts. It is a separate one so that a library can use it without the
// requirements of the vergo command. See docs/releasing.md for its tag.
module github.com/nickethier/vergo/pkg

go 1.25.0

require github.com/nickethier/goint v0.0.0-20270101222829-d373cc0e734c
