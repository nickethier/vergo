module example.org/stock

go 1.26.0

require (
	github.com/nickethier/vergo/pkg v0.0.0-00010101000000-000000000000
	google.golang.org/grpc v1.86.0
	google.golang.org/protobuf v1.36.12
)

require (
	github.com/nickethier/goint v0.0.0-20270102013927-fc4f1e4341ca // indirect
	golang.org/x/net v0.60.0 // indirect
	golang.org/x/sys v0.48.0 // indirect
	golang.org/x/text v0.42.0 // indirect
	google.golang.org/genproto/googleapis/rpc v0.0.0-20260921155816-b14227669459 // indirect
)

replace github.com/nickethier/vergo/pkg => ../../../pkg
