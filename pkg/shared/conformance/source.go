package conformance

import (
	"crypto/sha256"
	"encoding/hex"
)

// SavedSource describes a historical execution. ExecutionSHA256 identifies
// the steps replayed, independent of file formatting and provenance metadata.
// SourceSHA256 identifies the pre-promotion ITF bytes recorded in #meta.vergo.
type SavedSource struct {
	Kind            string `json:"kind"` // raw, annotated or promoted
	ExecutionSHA256 string `json:"execution_sha256"`
	SourceSHA256    string `json:"source_sha256,omitempty"`
	Seed            string `json:"seed,omitempty"`
}

// NewSavedSource pairs the digest computed before replay with the header
// returned by CheckBinding. Legacy annotations need not carry their own digest.
func NewSavedSource(execution string, header *Provenance) SavedSource {
	source := SavedSource{Kind: "raw", ExecutionSHA256: execution}
	if header != nil {
		source.Kind = "annotated"
		source.Seed = header.Seed
		if header.SourceSHA256 != "" {
			source.Kind = "promoted"
			source.SourceSHA256 = header.SourceSHA256
		}
	}
	return source
}

// Valid checks internal consistency. It cannot authenticate the original file
// or establish that the current model can generate the saved execution.
func (s SavedSource) Valid() bool {
	digest := func(sum string) bool {
		if len(sum) != sha256.Size*2 {
			return false
		}
		_, err := hex.DecodeString(sum)
		return err == nil
	}
	if !digest(s.ExecutionSHA256) {
		return false
	}
	switch s.Kind {
	case "raw":
		return s.SourceSHA256 == "" && s.Seed == ""
	case "annotated":
		return s.SourceSHA256 == ""
	case "promoted":
		return digest(s.SourceSHA256)
	}
	return false
}
