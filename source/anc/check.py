"""Finite checks for The Price of a Peak. Python 3.11+, standard library only."""
from collections import defaultdict
from functools import lru_cache
from itertools import accumulate, product
import json, sys

if not __debug__:
    raise SystemExit('Verification requires assertions. Disable Python optimization.')

def schedules(maxn):
    for n in range(1,maxn+1):
        for jumps in product(range(3),repeat=n-1):
            yield tuple(accumulate((0,)+jumps))

def answers(c):
    levels=sorted(set(c))
    q=0
    last=-2
    for v in levels:
        if v!=last+1:
            last=v
            q+=1
        else:
            last=-2
    k=len(levels)
    return q,k,min(q+1,k)

def exact(c,alphabet,mode="earliest"):
    # Oracle masks include every subset. States are bit sets of possible inputs.
    n=len(c)
    xs=list(product(range(alphabet),repeat=n))
    allx=(1<<len(xs))-1
    actions=set()
    for mask in range(1,1<<n):
        subset=[i for i in range(n) if mask>>i&1]
        partition=defaultdict(int)
        for j,x in enumerate(xs):
            if mode=="numeric":
                ans=max(c[i]+x[i] for i in subset)
            elif mode=="latest":
                ans=max((c[i]+x[i],i) for i in subset)
            else:
                ans=max((c[i]+x[i],-i) for i in subset)
            partition[ans]|=1<<j
        actions.add(tuple(sorted(partition.values())))
    # If a query partition refines another one, the latter can be omitted.
    pool=[p for p in actions if not any(len(p)<len(q) and
        all(any(t&s==s for t in p) for s in q) for q in actions)]
    def solve(with_time):
        goal=defaultdict(int)
        for j,x in enumerate(xs):
            v=max(x)
            goal[(v,x.index(v) if with_time else None)]|=1<<j
        goals=list(goal.values())
        # Batch optimum is set cover of all pairs with distinct required outputs.
        # Transpose to hitting set and drop redundant pair obligations.
        replies=[[next(k for k,s in enumerate(a) if s>>j&1) for a in pool] for j in range(len(xs))]
        labels=[next(k for k,s in enumerate(goals) if s>>j&1) for j in range(len(xs))]
        needs=set()
        for j,row in enumerate(replies):
            for i in range(j):
                if labels[i]!=labels[j]:
                    needs.add(sum(1<<z for z,(a,b) in enumerate(zip(row,replies[i])) if a!=b))
        keys=[]
        for h in sorted(needs,key=int.bit_count):
            if not any(u&h==u for u in keys):
                keys.append(h)
        @lru_cache(None)
        def hit(req):
            if not req: return 0
            return 1+min(hit(tuple(h for h in req if not (h>>z&1))) for z in range(len(pool)) if req[0]>>z&1)
        @lru_cache(None)
        def works(left,d):
            if any(left&s==left for s in goals): return True
            if not d: return False
            tried=set()
            for a in pool:
                parts=tuple(sorted((s&left for s in a if s&left),key=int.bit_count,reverse=True))
                if len(parts)<2 or parts in tried: continue
                tried.add(parts)
                if all(works(part,d-1) for part in parts): return True
            return False
        b=hit(tuple(keys))
        return b,next(i for i in range(b+1) if works(allx,i))
    if mode!='earliest': return solve(False)
    return solve(False)+solve(True)

def games(alphabet,limit):
    bad=[]
    total=0
    for c in schedules(limit):
        v,f,a=answers(c)
        found=exact(c,alphabet)
        total+=1
        if found!=(v,v,f,a): bad.append([c,found,(v,v,f,a)])
    print(json.dumps(dict(alphabet=alphabet,max_starts=limit,schedules=total,mismatches=len(bad),cases=bad),indent=1))

def blocks(c):
    # Records are inclusive endpoints in window coordinates.
    spans=[]
    for i,v in enumerate(c):
        if not i or c[i-1]!=v: spans.append([i,i])
        else: spans[-1][1]=i
    paths=[]
    for l,r in spans:
        if not paths or c[l]-c[paths[-1][-1][0]]>1: paths.append([])
        paths[-1].append((l,r))
    return paths

def optimal(c,alphabet):
    q,k,a=answers(c)
    if alphabet==2:
        a=q+(len(blocks(c)[-1])%2==0)
    return q,q,k,a

def lift(u,L,H):
    # Initialize L nonnegative residual slots. The rolling recurrence then
    # enforces each prescribed next sum without assuming independent windows.
    x=[0]*L
    for i in range(len(u)-1):
        x[i%L]+=max(0,u[i]-u[i+1])
    assert sum(x)<=H+u[0]
    x[0]+=H+u[0]-sum(x)
    for i in range(len(u)-1):
        x.append(x[i]+u[i+1]-u[i])
    assert min(x)>=0
    assert rolling(x,L)==tuple(H+v for v in u)
    return x

def rolling(x,L): return tuple(sum(x[i:i+L]) for i in range(len(x)-L+1))
def cuts(c,L):
    d=[0]*L
    d[0]=c[0]
    for i in range(len(c)-1):d.append(d[i]+c[i+1]-c[i])
    assert min(d)>=0 and rolling(d,L)==c
    return d

def plan(c):
    return [path[i:i+2] for path in blocks(c) for i in range(0,len(path),2)]

def play(c,L,H,binary,ask):
    ps=plan(c)
    defer=binary and len(ps[-1])==1
    best=None
    for p in (ps[:-1] if defer else ps):
        j,v=ask(p[0][0],p[-1][1]+L-1)
        h=v-c[j]
        if best is None or h>best[0]:
            best=(h,j,p)
    if defer and (best is None or best[0]==H):
        l,r=ps[-1][0]
        j,v=ask(l,r+L-1)
        return (H,0) if v-c[j]==H else (v-c[j],j)
    h,j,p=best
    if len(p)==2 and j>=p[1][0]:
        l,r=p[0]
        i,w=ask(l,r+L-1)
        if w-c[i]==h: j=i
    return h,j

def check_trace(c,L,x,d,binary,H):
    calls=[]
    def ask(a,b):
        assert 0<=a<=b<len(x) and b-a+1>=L
        calls.append((a,b))
        j=max(range(a,b-L+2),key=lambda i:sum(x[i:i+L]))
        return j,sum(x[j:j+L])
    v=rolling([i-j for i,j in zip(x,d)],L)
    true=(max(v),v.index(max(v)))
    found=play(c,L,H,binary,ask)
    assert found==true and len(calls)<=optimal(c,2 if binary else 3)[-1], (x,c,L,found,true,calls)

def proof_inputs(c,binary):
    levels=sorted(set(c))
    n=len(c)
    for i in range(len(levels)+1):
        yield tuple(int(levels.index(t)>=i) for t in c)
    for v in levels:
        yield tuple(int(t==v) for t in c)
    for p in (levels[-1:] if binary else levels):
        for v in levels:
            yield tuple(int(t>=p)+int(t==v)*(1 if v!=p else -1) for t in c)

def physical():
    obs=hard=long=0
    for c in schedules(5):
        for L in (1,2,3,4):
            d=cuts(c,L)
            for z in product(range(3),repeat=len(d)):
                check_trace(c,L,[i+j for i,j in zip(d,z)],d,False,0)
                obs+=1
            for binary in (False,True):
                for u in proof_inputs(c,binary):
                    z=lift(u,L,1)
                    check_trace(c,L,[i+j for i,j in zip(d,z)],d,binary,1)
                    hard+=1
    from random import Random
    rng=Random(24122026)
    for _ in range(500):
        n=rng.randrange(6,61)
        L=rng.randrange(1,45)
        c=tuple(accumulate([rng.randrange(20)]+rng.choices([0,1,1,2,4,11],k=n-1)))
        d=cuts(c,L)
        for binary in (False,True):
            u=[rng.randrange(2 if binary else 3) for j in c]
            H=L*2*n
            z=lift(u,L,H)
            check_trace(c,L,[i+j for i,j in zip(d,z)],d,binary,H)
            long+=1
        for u in proof_inputs(c,True):
            lift(u,L,1)
    print(json.dumps(dict(ternary_slot_traces=obs,constructed_checks=hard,seeded_checks=long),indent=2))

def cases():
    for a in (2,3):
        for c in schedules(6 if a==2 else 5): yield a,c
        if a==2:
            for j in product((1,2),repeat=6): yield a,tuple(accumulate((0,)+j))

def variants():
    print('alphabet,charges,levels,numeric_fixed,numeric_adaptive,latest_fixed,latest_adaptive')
    count=0
    for a,c in cases():
        k=len(set(c))
        result=exact(c,a,'numeric')+exact(c,a,'latest')
        assert result==(k,k,k,k),(a,c,result,k)
        print(a,'-'.join(map(str,c)),k,*result,sep=',')
        count+=1
    assert count==549

def extended():
    count=0
    print('alphabet,charges,fixed_value,adaptive_value,fixed_time,adaptive_time')
    for a,c in cases():
        ans=exact(c,a)
        assert ans==optimal(c,a),(c,a,ans,optimal(c,a))
        print(a,'-'.join(map(str,c)),*ans,sep=',')
        count+=1
    assert count==549

def simple(c,alphabet,time):
    """Second solver. Use intervals only, direct tuples and no query pruning."""
    from itertools import combinations
    n=len(c)
    states=tuple(product(range(1,1+alphabet),repeat=n))
    ranges=[(i,j) for i in range(n) for j in range(i,n)]
    def report(x,a,b):
        sums=[x[i]+c[i] for i in range(a,b+1)]
        winner=max(sums)
        return (winner,a+sums.index(winner))
    replies=[tuple(report(x,*r) for x in states) for r in ranges]
    targets=[(max(x), x.index(max(x)) if time else 0) for x in states]
    def enough(batch):
        answers={}
        for i,t in enumerate(targets):
            key=tuple(replies[r][i] for r in batch)
            if answers.setdefault(key,t)!=t:
                return False
        return True
    fixed=next(d for d in range(n+1) if any(
        enough(b) for b in combinations(range(len(ranges)),d)))
    @lru_cache(None)
    def depth(S):
        if len({targets[i] for i in S})==1:
            return 0
        scores=[]
        for r in replies:
            classes=defaultdict(list)
            for i in S: classes[r[i]].append(i)
            if len(classes)>1:
                scores.append(1+max(depth(tuple(v)) for v in classes.values()))
        return min(scores)
    return fixed,depth(tuple(range(len(states))))

def crosscheck():
    total=0
    for alphabet in (2,3):
        for c in schedules(4):
            result=simple(c,alphabet,False)+simple(c,alphabet,True)
            expected=optimal(c,alphabet)
            full=exact(c,alphabet)
            assert result==expected==full,(c,alphabet,result,expected,full)
            total+=1
    assert total==80
    print(json.dumps(dict(interval_games=total,matched=total)))

if __name__=='__main__':
    commands={'variants':variants,'extended':extended,'physical':physical,'crosscheck':crosscheck,
              'diagnostic':lambda: games(2,5)}
    if len(sys.argv)!=2 or sys.argv[1] not in commands:
        raise SystemExit('Usage: python3 -IBS check.py '+'|'.join(commands))
    commands[sys.argv[1]]()
