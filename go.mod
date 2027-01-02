module github.com/nickethier/vergo

go 1.26.0

// These versions can report a false rule as proved. See the notes for v0.3.0, v0.3.1, v0.4.0, v0.4.1 and v0.5.0.
retract [v0.1.0, v0.4.1]

require (
	github.com/klauspost/compress v1.21.0
	go.yaml.in/yaml/v3 v3.0.4
	golang.org/x/mod v0.41.0
	golang.org/x/tools v0.50.0
)

require github.com/nickethier/goint v0.0.0-20270102013927-fc4f1e4341ca // indirect

require (
	github.com/nickethier/vergo/pkg v0.5.0
	golang.org/x/sync v0.23.0 // indirect
)
