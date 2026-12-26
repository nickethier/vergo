package contracts

// Support exposes only standalone lemma modules. Each becomes a separate
// hashed input to the project, including in an agent's obligations packet.
func Support(name string) (string, bool) {
	switch name {
	case "Trace", "InsertionStep", "PartialStep", "InsertionFuel", "Partition", "Ordinary", "WordArithmetic", "IPv6Mask", "CIDR", "Heap", "BitsLen", "PdqSortLemmas", "UnicodeScalar", "FloatWhole", "FloatStep":
		src, err := files.ReadFile(name + ".lean")
		return string(src), err == nil
	}
	return "", false
}
