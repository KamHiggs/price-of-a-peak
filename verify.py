"""Run all deterministic checks. No package installation or network access."""
import csv
import hashlib
import io
import json
import os
from pathlib import Path
import subprocess
import sys
sys.dont_write_bytecode = True

ROOT = Path(__file__).resolve().parent
sys.path[:0] = [str(ROOT), str(ROOT/'tests')]
if not __debug__:
    raise SystemExit('Verification requires assertions')
import peak
import checks
import minimax
import replay
import repair
import grid
import door
import receipt

METHODS = ('runs','first','cyclic','runs_early','first_early','cyclic_early')


def table(rows):
    buf=io.StringIO()
    out=csv.writer(buf,lineterminator='\n')
    labels=['site','shape','B','peak','start','after','winner']
    out.writerow(labels+[m+'_'+unit for m in METHODS for unit in ('calls','ranges','bytes')])
    for row in rows:
        out.writerow([row[k] for k in labels]+[i for m in METHODS for i in row[m]])
    return buf.getvalue()


def totals(rows):
    return {m:dict(calls=sum(r[m][0] for r in rows),ranges=sum(r[m][1] for r in rows),
                   bytes=sum(r[m][2] for r in rows)) for m in METHODS}


def check_data():
    src=ROOT/'data/months.txt'
    digest=hashlib.sha256(src.read_bytes()).hexdigest()
    assert digest=='c0378b03d9c6a790aafd41c5ddc54a06552afe26f7e7b8c3ad6fc372156384a4'
    months=json.loads((ROOT/'data/coverage.json').read_text())['full']
    assert len(months)==37
    assert sum(r['n'] for r in months.values())==108192
    assert sum(r['flagged'] for r in months.values())==5074
    for name,x in replay.datasets():
        assert len(x)==months.pop(name)['n']
    assert not months


def run(save=False):
    def retain(name,x):
        p=ROOT/name
        s=x if isinstance(x,str) else json.dumps(x,indent=2)+'\n'
        if save:
            p.write_text(s,encoding='utf-8')
        assert p.read_text(encoding='utf-8')==s, 'replay mismatch in '+name
    check_data()
    pin=hashlib.sha256((ROOT/'MANIFEST.sha256').read_bytes()).hexdigest()
    assert receipt.check(pin)>0
    example = json.loads(subprocess.check_output([sys.executable,'-IBS','challenge.py']))
    assert example.pop('status')=='reproduced' and example==door.game.fixture()
    for raw,expected in [(b'{"mode":"adaptive","ranges":[[0,2],[2,4],[4,6]]}',0),
                         (b'{"mode":"fixed","ranges":[],"ranges":[]}',2)]:
        proc=subprocess.run([sys.executable,'-IBS','challenge.py','--try'],input=raw,capture_output=True)
        assert proc.returncode==expected
        if not expected:
            assert json.loads(proc.stdout)['status']=='counterexample'
    count=door.check()
    print("Green Door · cheaper query sets challenged",count,flush=True)
    ramp=grid.check()
    retain('results/grid.json',ramp)
    retain('examples/grid.json',grid.run([1+t//4 for t in range(103)],4))
    print('Unit grid',ramp,flush=True)
    inventory=json.loads((ROOT/'examples/inventory.json').read_text())
    certificate=peak.audit(**inventory)
    retain('examples/repair.json',certificate)
    retain('examples/offline.json',repair.offline())
    for a in [1,2]:
        result=subprocess.check_output([sys.executable,'-IBS',str(ROOT/'peak.py'),'refine'],
            input=(ROOT/f'examples/refine-{a}.json').read_bytes())
        row=repair.offline()['settings'][a]
        assert json.loads(result)['answer']==row['answer']
        assert json.loads(result)['patch']==row['patch']
    extra=repair.check()
    retain('results/repair.json',extra)
    print('Repair games',extra['games'],flush=True)
    for k,v in checks.examples().items():
        retain('examples/'+k+'.json',v)
    for op,answer in [('plan',checks.examples()['batch']),('decode',[10,2]),('inventory',certificate),('combine',[10,2])]:
        out=subprocess.check_output([sys.executable,'-IBS',str(ROOT/'peak.py'),'audit' if op=='inventory' else op],
                                    input=(ROOT/'examples'/(op+'.json')).read_bytes())
        assert json.loads(out)==answer
    results=minimax.experiment(peak.plan)
    print('Adaptive minimax',results,flush=True)
    assert results['games']==8064
    results.update(checks.random_checks())
    results['rejected']=checks.malformed()
    retain('results/constructions.json',[checks.greedy_gap(i) for i in range(2,33)])
    rows=replay.trial()
    assert len(rows)==925
    retain('results/replay.csv',table(rows))
    results['replays']=len(rows)
    results['batch_ties']=sum(r['cyclic'][0]==r['first'][0] for r in rows)
    results['adaptive_ties']=sum(r['cyclic_early'][0]==r['first_early'][0] for r in rows)
    for key in ['initial','targeted']:
        family=[r for r in rows if (r['shape']=='targeted')==(key=='targeted')]
        cases=[r for r in family if r['B']==1]
        assert len(cases)==(148 if key=='initial' else 37)
        results[key]=dict(cases=len(cases),
            changed=sum((r['peak'],r['start'])!=(r['after'],r['winner']) for r in cases),
            by_capacity={str(b):totals([r for r in family if r['B']==b]) for b in (1,2,4,8,'all')})
    retain('results/summary.json',results)
    snapshot=(ROOT/'lab.html').read_text().split('const sample=',1)[1].split(';\n',1)[0]
    assert json.loads(snapshot)==dict(offline=repair.offline(),pair=checks.examples()['two-worlds'],
        counts={k:results[k] for k in ['initial','targeted']},
        stress=json.loads((ROOT/'results/constructions.json').read_text()))
    print('SQL replays',results['replays'],'first-fit ties',results['batch_ties'],
          'adaptive ties',results['adaptive_ties'])
    print('PASS · deterministic Python checks')


if __name__=='__main__':
    os.chdir(ROOT)
    if sys.argv[1:] not in ([],['--python-only']):
        raise SystemExit('usage: python3 -IBS verify.py [--python-only]')
    run()
    if len(sys.argv)==1:
        subprocess.run(['sh','verify-lean.sh'],check=True)
