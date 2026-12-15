package core

// splitResults separates the ordinary result tuple from the post-state of
// a validated slice writer or receiver method. The flat IR and Lean ABI
// keep the latter last. An unmarked result stays a value even if its type
// matches the first input (including legacy scalar helpers lowered by value).
func (p *Program) splitResults() (values []string, postState string) {
	if !p.Writable && !p.WritableReceiver {
		return p.Results, ""
	}
	n := len(p.Results) - 1
	return p.Results[:n:n], p.Results[n]
}

// Version 3 models use explicit fuel and typed loop results.
func (p *Program) genericLoop() bool { return p.Version == 3 }
