import json, pathlib, re, subprocess, tempfile, time
P = pathlib.Path
source = P('../../../fixtures/cases.go').read_text()
names = ['Fits','Sum8','LowerBound','AppendRead']
with tempfile.TemporaryDirectory(dir='.') as job:
    root=P(job).resolve()
    (root/'go.mod').write_bytes(P('../../../fixtures/go.mod').read_bytes())
    (root/'cases.go').write_text(source)
    start=time.monotonic()
    status=subprocess.check_output([P('go2lean').resolve(),'compile','-workspace',root/'out','.'],cwd=root,text=True)
    print(status.replace(str(root),'.'), 'compile ms',round((time.monotonic()-start)*1000))
    model=next((root/'out/lean/Go2Lean/Generated/gossa').glob('*.lean')).read_text()
    assert '.appendSlice' in model and all('name := "'+name+'"' in model for name in names)
    def translate():
        start=time.monotonic()
        r=json.loads(subprocess.check_output(['./leanfran-go','translate'],input=json.dumps({'root':str(root)}),text=True))
        print('translate ms',round((time.monotonic()-start)*1000))
        return r
    assert not translate()['functions']
    print('zero unannotated models')
    spec="""def fitsSpec (c u r : UInt64) : Bool := decide (u.toNat + r.toNat ≤ c.toNat)
def sum8Spec (n : UInt8) : UInt8 := UInt8.ofNat (n.toNat * (n.toNat - 1) / 2)
def lowerBoundSpec (xs : Array UInt64) (key : UInt64) : Int64 :=
  Int64.ofNat (xs.toList.takeWhile (fun v => decide (v < key))).length"""
    (root/'block.go').write_text('package fixtures\nimport "github.com/conao3/leanfran-go"\nvar _ = leanfran.Lean(`'+spec+'`)\n')
    (root/'go.mod').write_text('module example.org/goleanspike\ngo 1.26\nrequire github.com/conao3/leanfran-go v0.17.0\nreplace github.com/conao3/leanfran-go => '+str(next(P('github.com/conao3').glob('leanfran-go@*')).resolve())+'\n')
    for kind in ['types','funcs','lean']:
        (root/f'leanfran_{kind}_gen.go').write_text('package fixtures\n')
    for name in names:
        tag=name[0].lower()+name[1:]+'Spec'
        source=source.replace('func '+name+'(', '//leanfran:model refines='+tag+'\nfunc '+name+'(')
    (root/'cases.go').write_text(source)
    result=translate()
    print([(f['id'],f.get('error','translated')) for f in result['functions']])
    assert len(result['modules'])==3 and 'nonlocal' in result['functions'][-1]['error']['message']
    ident=result['modules'][0]['module'].split('.')[1]
    code=f'import LeanGoLib.Go\nnamespace LeanGoEmbed.{ident}\n{spec}\nend LeanGoEmbed.{ident}\n'
    for mod in result['modules']:
        code+=re.sub(r'^import .*$', '',mod['text'],flags=re.M)
    code+=P('../proof.lean.in').read_text().replace('@ID@',ident)
    P('Proof.lean').write_text(code)
    start=time.monotonic()
    subprocess.run(['lean','Proof.lean'],check=True)
    print('checker ms',round((time.monotonic()-start)*1000))
