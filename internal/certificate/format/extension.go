package format

// N2 extensions keep the v1 envelope and step bounds. A v2 certificate
// must contain at least one extension. See the logical verification design.
const ExtendedVersion = 2
const (
	Identity byte = EqTrue + 1 + iota // node a equals its surviving child
	Fold                              // node a with literal children equals literal b
	HypEq                             // assumption index a is an equality, derive its operands
	Congr                             // parents a,b differ at one position by the preceding equality
)
