"""Run safety checks on bodies taken directly from the installed Go sources."""
import pathlib as pl
import re

import subprocess as sp
import tempfile

replays=[]

def go(*args):
    return sp.check_output(['go',*args],text=True).strip()

root=pl.Path(go('env','GOROOT'))/'src'
print(go('version'))
def extract(file, prefix, signature=None):
    text=(root/file).read_text()
    start=text.index('func '+prefix)
    end=text.index('\n}',start)+2
    src=text[start:end]
    if signature:
        src='func '+signature+' '+src[src.index('{'):]
    return src

def edit(src,a,b):
    assert src.count(a)==1,a
    return src.replace(a,b)

def require(src,pred):
    header=src.splitlines()[0]
    return edit(src,header,header+'\n @requires '+pred)

def check(name,src,expected='compiled',witness=None):
    if witness:
        # Only the extracted fixtures use this simple line-oriented erasure.
        plain='\n'.join(l for l in src.splitlines() if not l.strip().startswith('@'))
        replays.append((name,re.sub(r'^func \w+', 'func '+name,plain),witness))
    path=tmp/(name+'.go')
    path.write_text("package probe\n"+src+"\n")
    obj=path.with_suffix('.o')
    r=sp.run([str(tmp/'cg'),'-check',str(path),str(obj)],text=True,
             stderr=sp.STDOUT,stdout=sp.PIPE)
    good=expected=='compiled'
    if (r.returncode==0)!=good or obj.exists()!=good or expected not in r.stdout:
        raise RuntimeError(name+'\n'+src+'\n'+r.stdout)
    print(f"{name:32} {r.stdout.count(' proved '):2} proved   {expected}")

def run():
    for name,file in [('IndexByte','indexbyte'),('Count','count'),('LastIndexByte','lastindexbyte')]:
        src=extract('internal/bytealg/'+file+'_generic.go',name+'(')
        if name=='LastIndexByte':
            check(name+'Bare',src,'unproved: index bounds')
            src=edit(src,'i-- {','i-- {\n @invariant i < len(s)')
        check(name,src)
    equal=extract('slices/slices.go','Equal[','Equal(s1, s2 []int) bool')
    check('Equal',equal)
    check('EqualOneSidedGuard',edit(equal,'len(s1) != len(s2)','len(s1) < len(s2)'), 'unproved: index bounds','[]int{1},nil')
    index=extract('slices/slices.go','Index[','Index(s []int, v int) int')
    check('Index',index)
    check('IndexNext',edit(index,'s[i]','s[i+1]'),'unproved: index bounds','[]int{1},1')
    for name in ['Min','Max']:
        src=extract('slices/sort.go',name+'[',name+'(x []int) int')
        check(name+'Bare',src,'violation: panic unreachable')
        src=require(src,'len(x) > 0')
        check(name+'DomainOnly',src,'unproved: index bounds')
        src=edit(src,'i++ {','i++ {\n @invariant i >= 1')
        check(name,src)
        check(name+'PastEnd',edit(src,'i < len(x)','i <= len(x)'), 'unproved: index bounds','[]int{1}')
    for endian in ['littleEndian','bigEndian']:
        for bits in [16,32,64]:
            n=bits//8
            name=endian+'Uint'+str(bits)
            src=extract('encoding/binary/binary.go','('+endian+') Uint'+str(bits)+'(',name+'(b []byte) uint'+str(bits))
            check(name+'Bare',src,'violation: index bounds')
            check(name,require(src,'len(b) >= '+str(n)))
            check(name+'Short',require(src,'len(b) >= '+str(n-1)),'violation: index bounds',f'make([]byte,{n-1})')

with tempfile.TemporaryDirectory() as d:
    tmp=pl.Path(d)
    go('build','-buildvcs=false','-o',str(tmp/'cg'),'.')
    run()
    driver = """package main
import ("runtime"; "strings")
func replay(f func()) {
 defer func(){
  e,ok:=recover().(runtime.Error)
  if !ok || !strings.Contains(e.Error(),"index out of range"){ panic("expected index panic") }
 }()
 f()
}
"""
    driver += '\n'.join(body for _,body,_ in replays)
    driver += '\nfunc main(){\n'
    for name,_,args in replays:
        driver += 'replay(func(){'+name+'('+args+')})\n'
    driver += '}\n'
    (tmp/'replay.go').write_text(driver)
    go('run',str(tmp/'replay.go'))
    print(len(replays),'negative controls replayed with index panics')
