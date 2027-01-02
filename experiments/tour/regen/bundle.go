package main

type pinFile struct {
	Commit string `json:"commit"`
	Repo   string `json:"repo"`
}

type Bundle struct {
	Commit      string            `json:"commit"`
	Repo        string            `json:"repo"`
	GeneratedAt string            `json:"generated_at"`
	Tools       map[string]string `json:"tools"`
	WAL         WALTrial          `json:"wal"`
	Refund      Refund            `json:"refund"`
	Pipeline    Pipeline          `json:"pipeline"`
	Proofs      Proofs            `json:"proofs"`
	Messages    Messages          `json:"messages"`
	Checker     Checker           `json:"checker"`
	NTrack      NTrack            `json:"ntrack"`
	Contracts   []PRStatus        `json:"modular_contracts"`
	Guarantees  string            `json:"guarantees"`
	Excerpts    []Excerpt         `json:"excerpts"`
	Vendor      []VendorFile      `json:"vendor"`
}

type Excerpt struct {
	ID         string `json:"id"`
	File       string `json:"file"`
	StartLine  int    `json:"start_line"`
	EndLine    int    `json:"end_line"`
	Commit     string `json:"commit"`
	FileSHA256 string `json:"file_sha256"`
	Text       string `json:"text"`
	URL        string `json:"url"`
}

type Run struct {
	Command  string `json:"command"`
	Platform string `json:"platform"`
	Exit     int    `json:"exit"`
	Stdout   string `json:"stdout"`
	Stderr   string `json:"stderr"`
	Want     string `json:"want"`
}

type WALTrial struct {
	Proved bool              `json:"proved"`
	Choice string            `json:"choice"`
	Amd64  map[string]string `json:"amd64"`
	I386   map[string]string `json:"i386"`
	Runs   []Run             `json:"runs"`
}

type Refund struct {
	WrapSource  string `json:"wrap_source"`
	FixedSource string `json:"fixed_source"`
	Rule        string `json:"rule"`
	WrapTry     Run    `json:"wrap_try"`
	FixedVerify Run    `json:"fixed_verify"`
	WrapTests   Run    `json:"wrap_tests"`
	FixedTests  Run    `json:"fixed_tests"`
}

type Pipeline struct {
	ExtractJSON string `json:"extract_json"`
	EmitLean    string `json:"emit_lean"`
	ExtractRun  Run    `json:"extract_run"`
	EmitRun     Run    `json:"emit_run"`
}

type Check struct {
	Target      string `json:"target"`
	Platform    string `json:"platform"`
	Status      string `json:"status"`
	Translation string `json:"translation"`
	Property    string `json:"property"`
}

type ProofCase struct {
	Name    string  `json:"name"`
	Func    string  `json:"func"`
	Mutant  bool    `json:"mutant"`
	Missed  bool    `json:"missed"`
	Source  string  `json:"source"`
	Changed string  `json:"changed"`
	Checks  []Check `json:"checks"`
	GoTest  Run     `json:"go_test"`
	Verify  Run     `json:"verify"`
}

type Proofs struct {
	AcceptContract string      `json:"accept_contract"`
	NextContract   string      `json:"next_contract"`
	AcceptProof    string      `json:"accept_proof"`
	Cases          []ProofCase `json:"cases"`
}

type Step struct {
	Index    int            `json:"index"`
	Action   string         `json:"action"`
	Pick     string         `json:"pick"`
	High     int            `json:"high"`
	Writes   int            `json:"writes"`
	Rejected int            `json:"rejected"`
	Epoch    int            `json:"epoch"`
	A        int            `json:"a"`
	B        int            `json:"b"`
	Now      int            `json:"now"`
	Note     string         `json:"note"`
	Raw      map[string]any `json:"-"`
}

type TraceView struct {
	Label      string `json:"label"`
	Kind       string `json:"kind"`
	Steps      []Step `json:"steps"`
	ITF        string `json:"itf"`
	Replay     Run    `json:"replay"`
	FirstDiff  int    `json:"first_diff"`
	ModelOnly  bool   `json:"model_only"`
}

type Messages struct {
	Schedule     []string  `json:"schedule"`
	Original     TraceView `json:"original"`
	BuggyModel   TraceView `json:"buggy_model"`
	BuggyGo      TraceView `json:"buggy_go"`
	Recovery     TraceView `json:"recovery"`
	FirstDiff    int       `json:"first_diff"`
}

type CertStep struct {
	Index int    `json:"index"`
	Tag   string `json:"tag"`
	Words string `json:"words"`
	A     uint32 `json:"a"`
	B     uint32 `json:"b,omitempty"`
}

type Malformed struct {
	Name          string `json:"name"`
	Hex           string `json:"hex"`
	ObligationHex string `json:"obligation_hex"`
	WantErr       string `json:"want_err"`
}

type Checker struct {
	Example        string      `json:"example"`
	ObligationHex  string      `json:"obligation_hex"`
	ObligationNote string      `json:"obligation_note"`
	CertHex        string      `json:"cert_hex"`
	DamagedHex     string      `json:"damaged_hex"`
	DamageNote     string      `json:"damage_note"`
	Steps          []CertStep  `json:"steps"`
	Search         Run         `json:"search"`
	Malformed      []Malformed `json:"malformed"`
}

type PRStatus struct {
	Stage   string `json:"stage"`
	Number  int    `json:"number"`
	Title   string `json:"title"`
	State   string `json:"state"`
	URL     string `json:"url"`
	Summary string `json:"summary"`
	Live    bool   `json:"live"`
}

type NTrack struct {
	CheckedAt string     `json:"checked_at"`
	Stages    []PRStatus `json:"stages"`
}

type VendorFile struct {
	Path   string `json:"path"`
	SHA256 string `json:"sha256"`
	Source string `json:"source"`
}
