// Package specs holds Quint modules that a model of a distributed service can
// import, such as a network that loses messages. The command vergo model add
// copies one into a Go module, because Quint imports files by path.
package specs

import "embed"

//go:embed fencing.qnt network.qnt recovery.qnt response.qnt stream.qnt
var files embed.FS

// Block is a Quint module for use in other models.
type Block struct {
	Name  string // The module, and its file without .qnt.
	Alias string // A short name to import it as.
	About string // What it models, as a phrase.
	Go    string // What does the same to Go code, if anything does.
}

// Blocks are in the order in which most models need them.
var Blocks = []Block{
	{"network", "net", "single messages that arrive late, twice, out of order or never, and links that break", "simnet.Router in pkg/simnet holds the messages of your Go code until an action delivers or loses them"},
	{"stream", "tcp", "connections, as HTTP uses them, that break or stay silent at the wrong moment", "simnet.Streams in pkg/simnet carries the connections of your Go code, and net/http and gRPC run on it unchanged"},
	{"recovery", "disk", "a server that crashes and loses what it had not saved", "simnet.Store in pkg/simnet does the same to the data of your Go code"},
	{"fencing", "lease", "a lease that expires, with a token that lets storage refuse an old holder", ""},
	{"response", "rsp", "a deadline that counts steps, for a request that must get an answer", ""},
}

// Find returns the block with a name.
func Find(name string) (Block, bool) {
	for _, b := range Blocks {
		if b.Name == name {
			return b, true
		}
	}
	return Block{}, false
}

// File is the name of the block's file.
func (b Block) File() string { return b.Name + ".qnt" }

// Import is the line that a model beside the file needs.
func (b Block) Import() string {
	return `import ` + b.Name + ` as ` + b.Alias + ` from "./` + b.Name + `"`
}

// Source is the Quint module.
func (b Block) Source() []byte {
	data, err := files.ReadFile(b.File())
	if err != nil {
		panic(err) // Blocks and the embedded files belong together.
	}
	return data
}
