"""Restricted SQL reporter plus local baselines. Integer thousandths of Wh."""
import json
import random
import sqlite3
from collections import defaultdict
from itertools import groupby
from pathlib import Path

import peak

ROOT = Path(__file__).resolve().parents[1]


class Reporter:
    """The query has a single winner. Adjacent selected ranges must merge."""
    def __init__(self, data, length):
        self.conn = sqlite3.connect(':memory:')
        self.length, self.n = length, len(data)
        self.conn.execute('CREATE TABLE meter(t INTEGER PRIMARY KEY, v INTEGER)')
        self.conn.executemany('INSERT INTO meter VALUES(?,?)', enumerate(data))
        self.conn.execute(f"""CREATE TABLE windows AS
            SELECT i,s FROM (SELECT t AS i, SUM(v) OVER w AS s, COUNT(*) OVER w AS n
              FROM meter WINDOW w AS (ORDER BY t ROWS BETWEEN CURRENT ROW AND {length-1} FOLLOWING))
            WHERE n={length}""")
        self.conn.execute('CREATE UNIQUE INDEX starts ON windows(i)')
        self.reset(1)

    def reset(self, capacity):
        self.calls = self.ranges = self.bytes = 0
        self.capacity = capacity

    def __call__(self, runs):
        assert len(runs) <= self.capacity
        merged = []
        for a,b in sorted(runs):
            assert 0 <= a <= b < self.n
            if merged and a <= merged[-1][1]+1:
                merged[-1][1] = max(merged[-1][1],b)
            else:
                merged.append([a,b])
        valid = [(a,b-self.length+1) for a,b in merged if b-a+1 >= self.length]
        self.calls += 1
        self.ranges += len(runs)
        self.bytes += len(json.dumps(runs,separators=(',',':')))
        if not valid:
            return None
        condition = ' OR '.join(['i BETWEEN ? AND ?'] * len(valid))
        args = [i for pair in valid for i in pair]
        sql = 'SELECT s,i FROM windows WHERE '+condition+' ORDER BY s DESC, i ASC LIMIT 1'
        return self.conn.execute(sql,args).fetchone()


def datasets():
    with (ROOT/'data/months.txt').open() as f:
        for row in f:
            name,n = row.split()
            yield name,[int(next(f).split()[0])*1000 for _ in range(int(n))]


def scenarios():
    rng = random.Random(343)
    for mode,offsets in [
        ('spaced',[12*j for j in range(16)]),
        ('consecutive',list(range(16))),
        ('pairs',[12*(j//2)+2*(j%2) for j in range(16)]),
        ('varied',[12*j for j in range(16)]),
        ('targeted',None),
    ]:
        for name,x in datasets():
            n=len(x)
            d=[0]*n
            if offsets is not None:
                # RC34 retrospective selection, distinct from planner access.
                limit,s=max((min(x[i+t] for t in offsets),i)
                            for i in range(4,n-4-max(offsets)))
                for t in offsets:
                    d[s+t]=limit//1000*(rng.randint(1,999) if mode=='varied' else 500)
            else:
                j=max(range(n-3),key=lambda i:sum(x[i:i+4]))
                for t in sorted(range(j%96,n-2,96),key=lambda i:(abs(i-j),i))[:8]:
                    d[t]=d[t+2]=250000
            assert sum(v>0 for v in d)==16 and min(a-b for a,b in zip(x,d))>=0
            yield name,mode,x,d


def grouping(c,length,capacity,method):
    # Two controls, same access. Start with constant stretches of cost.
    # The stronger variant spans lower costs too. Pack in first-fit order.
    groups=defaultdict(list)
    pos=0
    for v,group in groupby(c):
        end=pos+sum(1 for _ in group)-1
        rows=groups[v]
        if method=='first' and rows and max(c[rows[-1][1]+1:pos]) < v:
            rows[-1][1]=end
        else:
            rows.append([pos,end])
        pos=end+1
    for v,rows in sorted(groups.items()):
        packs=[]
        for a,b in rows:
            for pack in packs:
                if len(pack)<capacity and pack[-1][1]+1<a:
                    pack.append([a,b+length-1])
                    break
            else:
                packs.append([[a,b+length-1]])
        for r in packs:
            yield v,r


def baseline(n,c,length,ask,jobs,early):
    best=None
    if early:
        height,j=ask([[0,n-1]])
        best=(height-c[j],j)
    for v,runs in jobs:
        if early and (v>=c[j] or height-v<best[0]):
            break
        s,i=ask(runs)
        candidate=(s-c[i],i)
        if best is None or peak.wins(candidate)>peak.wins(best):
            best=candidate
    return best


def full(x,d,L):
    net=[a-b for a,b in zip(x,d)]
    return max(((sum(net[i:i+L]),i) for i in range(len(net)-L+1)),key=peak.wins)


def trial():
    out=[]
    for name,mode,x,d in scenarios():
        L=4
        ask=Reporter(x,L)
        initial=ask([[0,len(x)-1]])
        want=full(x,d,L)
        c=peak.windows(d,L)
        try:
            for B in (1,2,4,8,len(x)):
                rec=dict(site=name,shape=mode,B=B if B!=len(x) else 'all',
                         peak=initial[0],start=initial[1],after=want[0],winner=want[1])
                plans=peak.plan(d,L,B)
                for method in ['runs','first','cyclic']:
                    for early in [False,True]:
                        ask.reset(B)
                        if method=='cyclic':
                            if early:
                                got=peak.adaptive(d,L,B,ask)
                            else:
                                replies=[ask(q['runs']) for q in plans['queries']]
                                got=peak.decode(d,L,B,replies)
                        else:
                            got=baseline(len(x),c,L,ask,grouping(c,L,B,method),early)
                        assert tuple(got)==want,(name,mode,method,early,B,got,want)
                        rec[method+('_early' if early else '')]=[ask.calls,ask.ranges,ask.bytes]
                assert rec['cyclic'][0] <= min(rec['first'][0],rec['runs'][0])
                assert rec['cyclic_early'][0] <= rec['cyclic'][0]
                out.append(rec)
        finally:
            ask.conn.close()
    return out
