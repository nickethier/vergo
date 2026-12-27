// Package stock has a gRPC service that reserves goods, and a client for it.
package stock

import (
	"context"
	"sync"

	"google.golang.org/grpc"
	"google.golang.org/protobuf/types/known/emptypb"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// Server takes one piece out of the stock for each order.
type Server struct {
	mu       sync.Mutex
	left     int
	reserved map[int32]bool
}

// NewServer starts with a number of goods in stock.
func NewServer(left int) *Server {
	return &Server{left: left, reserved: make(map[int32]bool)}
}

// Reserve takes the number of an order. A repeated order gets the same answer,
// but it takes nothing out of the stock.
func (s *Server) Reserve(_ context.Context, order *wrapperspb.Int32Value) (*emptypb.Empty, error) {
	s.mu.Lock()
	defer s.mu.Unlock()
	if !s.reserved[order.Value] {
		s.reserved[order.Value] = true
		s.left--
	}
	return &emptypb.Empty{}, nil
}

// Reserve asks the server once.
func Reserve(ctx context.Context, conn grpc.ClientConnInterface, order int32) error {
	return conn.Invoke(ctx, "/stock.Stock/Reserve", wrapperspb.Int32(order), &emptypb.Empty{})
}

// Register adds the service to a gRPC server. Most projects have protoc write
// this from a .proto file.
func Register(r grpc.ServiceRegistrar, s *Server) {
	r.RegisterService(&grpc.ServiceDesc{
		ServiceName: "stock.Stock",
		HandlerType: (*any)(nil),
		Methods: []grpc.MethodDesc{{
			MethodName: "Reserve",
			Handler: func(srv any, ctx context.Context, decode func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
				order := new(wrapperspb.Int32Value)
				if err := decode(order); err != nil {
					return nil, err
				}
				return srv.(*Server).Reserve(ctx, order)
			},
		}},
	}, s)
}
