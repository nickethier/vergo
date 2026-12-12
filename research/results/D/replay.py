"""Reproduce the loop pilot with Python 3, Go, and Lean on PATH."""
import csv
import hashlib
import json
import pathlib
import re
import subprocess
import tempfile
import time

DIR = pathlib.Path(__file__).resolve().parent
FIXTURES = DIR.parents[1] / 'fixtures'
source = (FIXTURES / 'cases.go').read_text()
lean = (DIR / 'Loops.lean').read_text()
sha = lambda text: hashlib.sha256(text.encode()).hexdigest()
header = (DIR.parents[1] / 'results.csv').read_text().strip().split(',')
rows, logs = [], []
versions = [subprocess.check_output(c, text=True).strip() for c in
            (['go', 'version'], ['lean', '--version'])]
print(*versions, sep='\n')


def trial(wd, which, label, cmd, code, status, note):
    t0 = time.monotonic()
    run = subprocess.run(cmd, cwd=wd, capture_output=True, text=True, timeout=90)
    ms = round((time.monotonic() - t0) * 1000)
    output = run.stdout + run.stderr
    print(label, ms, output, flush=True)
    if run.returncode or 'sorryAx' in output or 'warning:' in output:
        raise RuntimeError(label)
    logs.append({'label': label, 'sha256': sha(code), 'ms': ms, 'output': output})
    rows.append(['D', which, label, 1, sha(source), sha(lean), 'raw.json',
                 ' '.join(cmd), run.returncode, ms, ms if cmd[0] == 'lean' else '',
                 '', '', status, 'raw.json', 'hand-normalized models', note])


def func(name):
    return re.search(r'func ' + name + r'\(.*?\n}', source, re.S).group()


with tempfile.TemporaryDirectory() as tmp:
    wd = pathlib.Path(tmp)
    (wd/'go.mod').write_bytes((FIXTURES/'go.mod').read_bytes())
    (wd/'cases.go').write_text(source)
    sum8, lower = func('Sum8'), func('LowerBound')
    mutants = [
        sum8.replace('Sum8', 'Drop').replace('s += i', 'if i+1 < n { s += i }'),
        lower.replace('LowerBound', 'Upper').replace('xs[m] < key', 'xs[m] <= key'),
        lower.replace('LowerBound', 'NoStep').replace('lo = m + 1', 'lo = m')
             .replace('for lo < hi {', 'for lo < hi {\n oldLo, oldHi := lo, hi')
             .replace('\n\t}\n\treturn lo', '\n if lo == oldLo && hi == oldHi { return -1 }\n }\n return lo'),
        re.sub(r'\bi\b', 'index', sum8.replace('Sum8', 'AltSum')
               .replace('for i := uint8(0); i < n; i++ {', 'i := uint8(0)\n for i < n {')
               .replace('s += i', 's = s + i\n i++')),
        re.sub(r'\bm\b', 'pivot', lower.replace('LowerBound', 'AltLower')
               .replace('for lo < hi {', 'for {\n if lo >= hi { break }')),
    ]
    tests = 'package fixtures\nimport "testing"\n' + '\n'.join(mutants) + r'''
func TestControl(t *testing.T) {
    misses := 0
    for i:=0; i<256; i++ {
        n := uint8(i)
        want := uint8(i*(i-1)/2)
        if Sum8(n) != want || AltSum(n) != want { t.Fatal(i) }
        if Drop(n) != want { misses++ }
    }
    if misses != 254 { t.Fatal(misses) }
    t.Logf("K3 256 inputs, drop detected %d times, n=24 baseline=%d drop=%d", misses, Sum8(24), Drop(24))
    count := 0
    var visit func([]uint64, uint64)
    visit = func(xs []uint64, start uint64) {
        for k:=uint64(0); k<=4; k++ {
            want := 0
            for want<len(xs) && xs[want]<k { want++ }
            if LowerBound(xs,k)!=want || AltLower(xs,k)!=want { t.Fatal(xs,k) }
            count++
        }
        if len(xs)<8 {
            for v:=start; v<4; v++ { visit(append(xs,v),v) }
        }
    }
    visit(nil,0)
    xs := []uint64{1,3,3,9}
    if Upper(xs,3)!=3 || LowerBound(xs,3)!=1 || NoStep([]uint64{1},2)!=-1 { t.Fatal("mutants") }
    t.Logf("K4 %d cases, duplicate witness expected=1 got=3, no-step repeated (0,1)", count)
}
'''
    (wd/'variants_test.go').write_text(tests)
    trial(wd, 'K3+K4', 'Go-witnesses', ['go', 'test', '-count=1', '-v', '.'],
          tests, 'witnessed defect', 'Deliberate mutants in temporary copies only')
    for arm in ['full', 'direct', 'recursive', 'renamed']:
        code = lean
        if arm in ['direct', 'recursive']:
            # Leave shared definitions unchanged. Remove composition and the other proof.
            other = 'recursive' if arm == 'direct' else 'direct'
            code = re.sub(r'^theorem ' + other + r' .*?\n\n', '', code, flags=re.M | re.S)
            code = re.sub(r'^theorem agree .*?^end Lower', '#print axioms '+arm+'\nend Lower', code, count=1, flags=re.M | re.S)
            code = code.split('theorem total')[0] + '#print axioms '+arm+'\nend Sum8\n'
        if arm == 'renamed':
            code = re.sub(r'\bi\b', 'index', code)
            code = re.sub(r'\bmid\b', 'pivot', code)
        (wd/'Loops.lean').write_text(code)
        trial(wd, 'K3+K4', arm, ['lean', 'Loops.lean'], code,
              'model proved', 'Shared definitions. Only full and renamed include input wrappers.')
with (DIR/'results.csv').open('w',newline='') as f:
    csv.writer(f,lineterminator='\n').writerows([header]+rows)
(DIR/'raw.json').write_text(json.dumps({'toolchains': versions, 'sources': {
    'fixtures/cases.go': sha(source), 'Loops.lean': sha(lean), 'replay.py': sha(pathlib.Path(__file__).read_text())},
    'runs': logs}, indent=2)+'\n')
