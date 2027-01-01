module github.com/nickethier/vergo/experiments/tour

go 1.26.0

require github.com/nickethier/vergo v0.0.0

require (
	golang.org/x/mod v0.41.0 // indirect
	golang.org/x/sync v0.23.0 // indirect
	golang.org/x/tools v0.50.0 // indirect
)

replace github.com/nickethier/vergo => ../..

replace github.com/nickethier/vergo/pkg => ../../pkg
