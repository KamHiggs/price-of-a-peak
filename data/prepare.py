"""Extract counter differences. UTC, integer Wh, no gap filling here."""
from datetime import datetime,timedelta,timezone
import pathlib, csv, hashlib,sys,calendar,json,itertools
from decimal import Decimal
from collections import defaultdict
from pathlib import Path
src=Path(sys.argv[1] if len(sys.argv)>1 else 'ops.csv')
assert hashlib.sha256(src.read_bytes()).hexdigest()=='eca7dee5ac6e53373cd0209bc05ba3383cd860bfa5d5e995f74fa78db8857c58'
def wh(a):
    w=Decimal(a)*1000
    assert int(w)==w, a
    return int(w)
d=defaultdict(list)
prev={}
last=None
with src.open() as f:
    r=csv.reader(f)
    names=next(r)
    for a in r:
        ts=datetime.fromisoformat(a[0])
        assert last==None or ts-last==timedelta(minutes=15)
        last=ts
        for site,cols in [('warehouse',(2,3,4)),('research',(19,25,26))]:
            v=tuple(wh(a[j]) for j in cols) if all(a[j] for j in cols) else None
            flag=any(names[j] in a[-1] for j in cols)
            p,pf=prev.get(site,(None,False))
            if p and v:
                z=[x-y for x,y in zip(v,p)]
                d[site,a[0][:7]].append(z+[int(pf or flag)])
            prev[site]=v,flag
out,skip={},{}
for (site,month),data in sorted(d.items()):
    key=site+'-'+month
    n=96*calendar.monthrange(*map(int,month.split('-')))[1]
    if len(data)!=n:skip[key]=[len(data),n];continue
    out[key]=data
print('excluded incomplete',skip)
print('full',len(out), 'negative deltas',sum(min(row[:3])<0 for v in out.values() for row in v),'flagged',sum(row[-1] for v in out.values() for row in v))
print('range',min(min(row[:3]) for v in out.values() for row in v),max(max(row[:3]) for v in out.values() for row in v))
Path('months.txt').write_text(''.join(k+' '+str(len(v))+'\n'+''.join(' '.join(map(str,row))+'\n' for row in v) for k,v in out.items()))
Path('coverage.json').write_text(json.dumps(dict(excluded=skip,full={k:dict(n=len(v),flagged=sum(r[-1] for r in v),negative=sum(min(r[:3])<0 for r in v)) for k,v in out.items()}),indent=2)+'\n')
