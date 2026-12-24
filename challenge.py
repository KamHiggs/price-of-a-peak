"""A six-window opponent. Submit ranges, never executable code."""
import json
from pathlib import Path
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT))
import peak

N = 6
CUT = [t//2 for t in range(N+1)]
BASE = [d+1 for d in CUT]
PAIRS = [[i, i+2] for i in range(0,N,2)]


def windows(x):
    return [a+b for a,b in zip(x,x[1:])]


def score(s, ids):
    i = min(ids, key=lambda j: (-s[j],j))
    return [s[i], i]


def world(x, ranges):
    s = windows(x)
    adj = windows([v-d for v,d in zip(x,CUT)])
    return dict(slots=x, original=s, adjusted=adj,
                replies=[score(s,range(a,b)) for a,b in ranges],
                answer=score(adj,range(N)))


def family(mode):
    if mode == "fixed":
        for i in range(N+1):
            yield [v+int(t>i and (t-i)%2==1) for t,v in enumerate(BASE)]
    else:
        yield BASE
        for i in (0,1,3,5):
            sign = -1 if i==0 else 1
            def pulse(t):
                return int(t>i and (t-i)%2==0)
            yield [v+sign*(pulse(t+1)-pulse(t)) for t,v in enumerate(BASE)]


def challenge(request):
    if type(request) is not dict or set(request) != {'mode','ranges'}:
        raise ValueError("expected exactly mode and ranges")
    mode, ranges = request['mode'], request['ranges']
    if mode not in ('fixed','adaptive') or type(ranges) is not list or len(ranges)>32:
        raise ValueError("choose fixed or adaptive and at most 32 reports")
    if not all(type(r) is list and len(r)==2 and all(type(t) is int for t in r)
               and 0<=r[0]<r[1]<=N for r in ranges):
        raise ValueError("each raw range must satisfy 0 <= lo < hi <= 6")
    worlds = [world(x,ranges) for x in family(mode)]
    comparisons = (zip(worlds, worlds[1:]) if mode=='fixed'
                   else ((worlds[0],w) for w in worlds[1:]))
    for left,right in comparisons:
        if left['replies']==right['replies'] and left['answer']!=right['answer']:
            return dict(**request,status='counterexample',worlds=[left,right])
    return dict(**request,status='inconclusive',worlds=[])


def fixture():
    two = challenge(dict(mode="adaptive",ranges=PAIRS))['worlds']
    for w in two:
        log = []
        def ask(runs):
            [r] = runs
            log.append(r)
            return score(w['original'],range(*r))
        ans = peak.exact_grid(CUT,2,ask,unit_grid_confirmed=True)
        if log!=PAIRS+[[0,1]] or ans!=w['answer']:
            raise ValueError("strategy disagrees with the independent full scan")
        w['extra'] = score(w['original'],[0])
    return dict(schema=1, length=2, cuts=CUT, units="exact integers", queries=PAIRS,
                contract="One inclusive raw interval per call. Reply and goal are [max, earliest zero-based start].",
                extra_query=[0,1], worlds=two, replay="python3 -IBS challenge.py")


def strict(items):
    obj = dict(items)
    if len(obj)!=len(items):
        raise ValueError('duplicate field')
    return obj


def main():
    if sys.argv[1:]==['--try']:
        return challenge(json.load(sys.stdin,object_pairs_hook=strict))
    if sys.argv[1:]:
        raise ValueError("usage: python3 -IBS challenge.py [--try]")
    example = fixture()
    if example!=json.loads((ROOT/'challenge.json').read_text(), object_pairs_hook=strict):
        raise ValueError('saved challenge differs from replay')
    return dict(status='reproduced', **example)


if __name__=='__main__':
    try:
        print(json.dumps(main(),separators=(',',':')))
    except (ValueError, OSError, RecursionError) as e:
        print(json.dumps(dict(status='error',reason=str(e))),file=sys.stderr)
        raise SystemExit(2)
