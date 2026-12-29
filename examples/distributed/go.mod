// The examples that test Go code against a Quint model. They are a module of
// their own because they use the module in pkg/, which the vergo command must
// not require.
module github.com/nickethier/vergo/examples/distributed

go 1.26.0

replace (
	github.com/nickethier/vergo => ../..
	github.com/nickethier/vergo/pkg => ../../pkg
)

require (
	github.com/nickethier/vergo v0.0.0-00010101000000-000000000000
	github.com/nickethier/vergo/pkg v0.0.0-00010101000000-000000000000
)

require go.yaml.in/yaml/v3 v3.0.4 // indirect
