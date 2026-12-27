// Package counter has a client that asks a server to add one to a total. The
// messages between them can get lost or arrive twice.
package counter

// A Message is a request, or the answer to one if Done is set.
type Message struct {
	Request int
	Done    bool
}

// Server adds one to its total for each request.
type Server struct {
	send    func(Message)
	counted map[int]bool
	total   int
}

// NewServer takes a function that sends a message to the client.
func NewServer(send func(Message)) *Server {
	return &Server{send: send, counted: make(map[int]bool)}
}

// Receive handles a message from the client. A repeated request gets another
// answer, because the first may be lost, but it does not count again.
func (s *Server) Receive(m Message) {
	if !s.counted[m.Request] {
		s.counted[m.Request] = true
		s.total++
	}
	s.send(Message{Request: m.Request, Done: true})
}

// Client numbers its requests from one.
type Client struct {
	send     func(Message)
	asked    int
	answered map[int]bool
}

// NewClient takes a function that sends a message to the server.
func NewClient(send func(Message)) *Client {
	return &Client{send: send, answered: make(map[int]bool)}
}

// Ask makes a new request.
func (c *Client) Ask() {
	c.asked++
	c.send(Message{Request: c.asked})
}

// Retry sends a request again if it has no answer yet.
func (c *Client) Retry(request int) {
	if !c.answered[request] {
		c.send(Message{Request: request})
	}
}

// Receive handles an answer from the server.
func (c *Client) Receive(m Message) {
	c.answered[m.Request] = true
}
