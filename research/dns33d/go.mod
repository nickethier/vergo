module example.org/dnspilot

go 1.26.0

require (
	github.com/miekg/dns v1.1.74
	github.com/nickethier/vergo/pkg v0.0.0-00010101000000-000000000000
)

require (
	github.com/nickethier/goint v0.0.0-20270102013927-fc4f1e4341ca // indirect
	golang.org/x/net v0.63.0 // indirect
	golang.org/x/sys v0.50.0 // indirect
)

replace github.com/nickethier/vergo/pkg => ../../pkg
