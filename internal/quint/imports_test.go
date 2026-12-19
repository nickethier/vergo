package quint

import (
	"os"
	"path/filepath"
	"slices"
	"testing"
)

const fieldsSpec = `module fields {
  var m: { from: str, to: str }
  action init = m' = { from: "a", to: "b" }
  action step = m' = m
  val ok = m.from != m.to
}`

func TestLocalImports(t *testing.T) {
	for _, tc := range []struct {
		src  string
		want []string
	}{
		{fieldsSpec, nil},
		{`module m { pure val n = 0observation ok = n == 0or n == 1 }`, nil},
		{`module m { pure val n = 0x1import lib.* from "./lib" }`, []string{"./lib.qnt"}},
		{`module m { pure val n = 1_2import lib.* from "./lib" }`, []string{"./lib.qnt"}},
		{` /* comment */ #! /*
module m { import lib.* from "./lib"
// */
}`, []string{"./lib.qnt"}},
		{`#!/usr/bin/env quint // import nope from "bogus"
module example {
  import from as as
  import local.from
  import local(from = { from: "import", to: "from" }).*
  pure val s = "import ghost from
     fake"
  // import phantom.* from "missing"
  pure val t = "\"
  import as::from as from from /* real */
    "../shared"
}`, []string{"../shared.qnt"}},
		{`import a.* from "a"
		  import b.from from "b"
		  import c as from from "./c"
		  import d from "d.qnt"
		  import e(from = f([1, 2], { from: ")" }), y = 3,).* from "e"
		  import f(x = (1, 2)) as foo::bar from // comment
		     "f"`, []string{"a.qnt", "b.qnt", "./c.qnt", "d.qnt.qnt", "e.qnt", "f.qnt"}},
	} {
		got, err := localImports([]byte(tc.src))
		if err != nil || !slices.Equal(got, tc.want) {
			t.Errorf("localImports(%s) = %v, %v, want %v", tc.src, got, err, tc.want)
		}
	}
}

func TestLocalImportsMalformed(t *testing.T) {
	for _, src := range []string{
		`import l : : sub from "x"`, `import module`, `import l as def from "x"`,
		`import l.* from "C:/missing"`, `import l(x == y) as n from "x"`,
		`import`, `import from "x"`, `import l from`, `import l as`, `import l.* as n from "x"`,
		`import l.* from x`, `import l.* from "x" from "y"`, `import l.* "x"`,
		`import l.* from ""`, `import l.* from "/tmp/abs"`, `import l.* from "..\lib"`,
		`import l.* from "x`, `import l.* from /*`, `import l as n /*`,
		`import l(x = ) as n from "x"`, `import l(x = [1, 2) as n from "x"`,
		`import l(x = 1) from "x"`, `import l(x = import hidden.* from "x") as n`,
	} {
		if got, err := localImports([]byte(src)); err == nil {
			t.Errorf("accepted %q as %v", src, got)
		}
	}
}

func fieldsFixture(t *testing.T) (spec, dep string) {
	t.Helper()
	dir := t.TempDir()
	dep = writeFile(t, filepath.Join(dir, "lib.qnt"), `module lib {
	  const source: str
	  pure val sender = source
	}`, 0600)
	writeFile(t, filepath.Join(dir, "middle.qnt"), `module middle {
	  import lib(source = { from: "a", to: "b" }.from) as l from
	    /* instance */ "./lib"
	  pure val v = l::sender
	}`, 0600)
	spec = writeFile(t, filepath.Join(dir, "fields.qnt"), `module fields {
	  import middle as m from "./middle"
	  var packet: { from: str, to: str }
	  action init = packet' = { from: m::v, to: "b" }
	  action step = packet' = packet
	  val ok = packet.from != packet.to
	}`, 0600)
	return spec, dep
}

func TestClosureTracksInstanceThroughAlias(t *testing.T) {
	spec, dep := fieldsFixture(t)
	before, files, err := SpecClosureSHA256(spec)
	if err != nil || len(files) != 3 || files["lib.qnt"] == "" {
		t.Fatalf("closure = %v, %v", files, err)
	}
	writeFile(t, dep, `module lib { const source: str pure val sender = "b" }`, 0600)
	if after, _, err := SpecClosureSHA256(spec); err != nil || after == before {
		t.Fatalf("instance edit undetected: %v", err)
	}
	if err := os.Remove(dep); err != nil {
		t.Fatal(err)
	}
	if _, _, err := SpecClosureSHA256(spec); err == nil {
		t.Fatal("accepted missing instance source")
	}
}

func TestImportFieldsSimulation(t *testing.T) {
	r, ctx := integrationRunner(t)
	spec, _ := fieldsFixture(t)
	got, err := r.Simulate(ctx, SimOpts{Spec: spec, Main: "fields", Invariant: "ok", Samples: 2, MaxSteps: 3, Seed: "1"})
	if err != nil || got.Status != "simulated" {
		t.Fatalf("fields simulation = %+v, %v", got, err)
	}
}

func TestClosureLineEndings(t *testing.T) {
	dir := t.TempDir()
	// The entry comment includes /* through LF. Normalizing the bare CR
	// here would hide the import. In middle the CR ends the comment.
	root := writeFile(t, filepath.Join(dir, "root.qnt"), "module root { // x\r/*\nimport middle.* from \"./middle\"\n// */\n}", 0600)
	middle := writeFile(t, filepath.Join(dir, "middle.qnt"), "module middle { // x\rimport lib.* from \"./lib\"\n}", 0600)
	writeFile(t, filepath.Join(dir, "lib.qnt"), "module lib {}", 0600)
	_, files, err := SpecClosureSHA256(root)
	if err != nil || len(files) != 3 || files["lib.qnt"] == "" {
		t.Fatalf("closure = %v, %v", files, err)
	}
	if raw, err := FileSHA256(middle); err != nil || files["middle.qnt"] != raw {
		t.Fatalf("missing original byte digest %s: %v", raw, err)
	}
}
