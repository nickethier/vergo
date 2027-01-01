"""Capture generated modules from the opt-in production baseline, using a test-only Go overlay."""
from pathlib import Path
import json, os, subprocess, sys
root = Path(sys.argv[1]).resolve()
root.mkdir()
src = Path('internal/check/modules.go').resolve()
test = Path('cmd/vergo/proofbench_test.go').resolve()
def replace(path, old, new):
    text = path.read_text()
    assert text.count(old) == 1
    dest = root/path.name
    dest.write_text(text.replace(old,new))
    return str(dest)
dest = replace(src, 'os.RemoveAll(p.dir)', '''if _,err:=os.Stat(filepath.Join(p.dir,"Model.lean"));err==nil {
        if err:=os.CopyFS(os.Getenv("VERGO_CAPTURE"),os.DirFS(p.dir));err!=nil{panic(err)}
    }
    os.RemoveAll(p.dir)''')
mod = Path(dest)
mod.write_text(mod.read_text().replace('step(LibraryStep)', '''if b,e:=os.ReadFile(filepath.Join(p.dir,paths[i]+".lean"));e==nil {
        if err:=os.WriteFile(filepath.Join(p.dir,"Quick.lean"),b,0600);err!=nil{panic(err)}
    }
    step(LibraryStep)'''))
driver=replace(test, 'row := baselineRecord', 't.Setenv("VERGO_CAPTURE",filepath.Join(filepath.Dir(path),pass+"-"+tc.Name))\n row := baselineRecord')
overlay=root/'overlay.json'
overlay.write_text(json.dumps({'Replace':{str(src):dest,str(test):driver}}))
subprocess.run(['go','test','-buildvcs=false','-overlay',str(overlay),'-count=1','-timeout=30m','-v','-run','^TestProofBaseline$','./cmd/vergo'],env=dict(os.environ,VERGO_E1_OUT=str(root/'baseline.jsonl')),check=True)
