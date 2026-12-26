module github.com/nickethier/vergo

go 1.26.0

// A map literal with a computed key before an equal constant key had the wrong
// value in the model, so a false rule could be reported as proved.
retract [v0.1.0, v0.2.0]

require (
	github.com/klauspost/compress v1.21.0
	go.yaml.in/yaml/v3 v3.0.4
	golang.org/x/mod v0.41.0
	golang.org/x/tools v0.50.0
)

require golang.org/x/sync v0.23.0 // indirect
