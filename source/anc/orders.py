"""Exact interval plans and checks for arbitrary prices. Standard library only."""
from itertools import product
import json
from functools import lru_cache

if not __debug__:
    raise SystemExit('Enable Python assertions to run checks.')

def plans(c):
    """Return (E report plan, B report plan, E witnesses, B witnesses).
    Closed intervals in start coordinates. Only comparisons and unit tests.
    """
    active=[]
    nodes=[]
    # A node is [price, left, right, first, child, latest].
    for i,v in enumerate(c):
        child=None
        while active and active[-1][0]<v:
            child=active.pop()
            child[2]=i-1
        if active and active[-1][0]==v:
            active[-1][5]=i
            continue
        if child is not None and child[0]!=v-1:
            child=None
        left=active[-1][5]+1 if active else 0
        node=[v,left,len(c)-1,i,child,i]
        active.append(node)
        nodes.append(node)
    # Parents are created later. Process paths from the highest price down.
    used=set()
    val=[]
    reps=[]
    for _,l,r,f,child,_ in reversed(nodes):
        if f in used: continue
        val.append((l,r))
        reps.append(f)
        if child is not None: used.add(child[3])
    return val,[(a,b) for _,a,b,_,_,_ in nodes],reps,[x[3] for x in nodes]

def cover(c,S,kind):
    m=max(c[i] for i in S)
    top={i for i in S if c[i]==m}
    if kind=='D': return top
    f=min(top)
    return top|{i for i in S if i<f and c[i]==m-1}

def ranges(n):
    return [tuple(range(i,j+1)) for i in range(n) for j in range(i,n)]

def check_cert(c):
    v,b,w,t=plans(c)
    n=len(c)
    assert len(v)<=len(b)<=2*len(v)
    for qs,reps,name in [(v,w,'C'),(b,t,'D')]:
        assert len(set(reps))==len(qs)
        identified=set()
        for i,j in qs:
            assert 0<=i<=j<n
            identified.update(cover(c,range(i,j+1),name))
        assert identified==set(range(n)),c
        for S in ranges(n):
            assert len(cover(c,S,name).intersection(reps))<=1,(name,c,S,reps)
    return len(v),len(b)

def mincover(c,queries,kind):
    masks=set(sum(1<<i for i in cover(c,q,kind)) for q in queries)
    @lru_cache(None)
    def solve(left):
        if left==0: return 0
        return 1+min(solve(left & ~z) for z in masks if z & (left & -left))
    return solve((1<<len(c))-1)

def exact(c,alphabet,queries,mode='early',pair=False):
    """No price-based reductions or cover information in this solver."""
    xs=list(product(range(1,alphabet+1), repeat=len(c)))
    index={}
    for S in queries:
        buckets={}
        for j,x in enumerate(xs):
            high=max(x[i]+c[i] for i in S)
            if mode=='numeric': reply=high
            else:
                direction=min if mode=='early' else max
                reply=(high,direction(i for i in S if x[i]+c[i]==high))
            buckets[reply]=buckets.get(reply,0)|(1<<j)
        index[tuple(sorted(buckets.values()))]=None
    partitions=list(index)
    def solve(need_time):
        goals={}
        for j,x in enumerate(xs):
            key=(max(x),x.index(max(x)) if need_time else None)
            goals[key]=goals.get(key,0)|(1<<j)
        # Enumerate incompatible pairs and hit every pair with a query.
        masks=[[next(y for y in p if y>>j&1) for p in partitions] for j in range(len(xs))]
        obligations=set()
        for j,x in enumerate(xs):
            g=goals[max(x),x.index(max(x)) if need_time else None]
            for i in range(j):
                if not g>>i&1:
                    obligations.add(sum(1<<d for d,mask in enumerate(masks[j]) if not mask>>i&1))
        minima=[]
        for z in sorted(obligations,key=int.bit_count):
            if not any(y&z==y for y in minima): minima.append(z)
        @lru_cache(None)
        def cost(todo):
            if not todo: return 0
            return 1+min(cost(tuple(x for x in todo if not x>>i&1)) for i in range(len(partitions)) if todo[0]>>i&1)
        budget=cost(tuple(minima))
        @lru_cache(None)
        def possible(left,depth):
            if any(left&g==left for g in goals.values()):return True
            if depth==0:return False
            for p in partitions:
                parts=[s&left for s in p if s&left]
                if len(parts)>1 and all(possible(s,depth-1) for s in sorted(parts,key=int.bit_count,reverse=True)):
                    return True
            return False
        return budget,next(k for k in range(budget+1) if possible((1<<len(xs))-1,k))
    return solve(False)+(solve(True) if mode=='early' or pair else ())

def compare(c,a,Q):
    e=mincover(c,Q,'C')
    b=mincover(c,Q,'D')
    values=exact(c,a,Q)
    assert values[:3]==(e,e,b) and e<=values[3]<=b,(c,a,values,e,b)
    return values

def examples(m):
    up=tuple(4*i for i in range(m))
    costs=up[::-1]+tuple(1+j for j in up)
    return [tuple(sorted(costs)),costs]

def slots(u,L):
    """Minimum starting balance for each residue of sliding differences."""
    bal=[0]*L
    need=[0]*L
    for i,(a,b) in enumerate(zip(u,u[1:])):
        r=i%L
        bal[r]+=b-a
        need[r]=max(need[r],-bal[r])
    if sum(need)>u[0]:return None
    z=need[:]
    z[0]+=u[0]-sum(need)
    for i,(a,b) in enumerate(zip(u,u[1:])):
        z.append(z[i]+b-a)
    assert min(z)>=0 and [sum(z[i:i+L]) for i in range(len(u))]==list(u)
    return z

def boundary():
    total=good=hard=0
    for L in range(1,5):
        for n in range(1,6):
            feasible={tuple(sum(z[i:i+L]) for i in range(n)) for z in product(range(3),repeat=n+L-1)}
            for u in product(range(3),repeat=n):
                yes=slots(u,L) is not None
                assert yes==(u in feasible)
                total+=1
                good+=int(yes)
    for m in (1,2,3,7,50):
        c=examples(m)[1]
        y=[1]*m+[2]*m
        n=2*m
        for L in (1,2,5,37):
            d=slots(c,L)
            assert d is not None
            for change in range(-1,n):
                u=[v+int(i==change) for i,v in enumerate(y)]
                z=slots(u,L)
                assert z is not None
                x=[a+b for a,b in zip(d,z)]
                raw=[sum(x[i:i+L]) for i in range(n)]
                assert raw==[a+b for a,b in zip(c,u)]
                if change<0:
                    base=raw
                    assert all(abs(a-b)>=2 for i,a in enumerate(raw) for b in raw[:i])
                else:
                    assert (max(u),u.index(max(u)))!=(max(y),m)
                    assert sorted(range(n),key=base.__getitem__)==sorted(range(n),key=raw.__getitem__)
                hard+=1
    choices=[y for y in product(range(2),repeat=3) if slots(y,2) is not None]
    assert len(choices)==7 and all(max(y)==max(y[0],y[2]) for y in choices)
    for Q in ranges(3):
        seen={}
        for y in choices:
            raw=tuple(v+2*k for k,v in enumerate(y))
            reply=max((raw[t],-t) for t in Q)
            seen.setdefault(reply,set()).add(max(y))
        assert any(len(v)>1 for v in seen.values())
    for n in range(3,8):
        restricted=[tuple(range(n))]+[(i,) for i in range(n)]
        assert exact((0,)*(n-1)+(1,),2,restricted)==(1,1,n,n)
    assert exact((0,0),2,ranges(2),'numeric',pair=True)==(1,1,2,2)
    return dict(restricted_binary=5,numeric_pair=1,feasibility=total,realizable=good,nested_slot_traces=hard,zero_mass_games=1,zero_mass_value_cost=2)

def run():
    lengths=0
    for n in range(1,8):
        for c in product(range(4),repeat=n):
            check_cert(c)
            lengths+=1
    result=dict(boundary=boundary(),geometry=lengths,matched=0,orientation=0,examples=[])
    for n in range(1,5):
        intervals=ranges(n)
        subsets=[tuple(i for i in range(n) if (1<<i)&m) for m in range(1,1<<n)]
        for c in product(range(3),repeat=n):
            e,b=check_cert(c)
            for a in (2,3):
                for Q in (intervals,subsets):
                    values=compare(c,a,Q)
                    if Q is intervals:assert values[:3]==(e,e,b)
                    result['matched']+=1
                assert exact(c,a,intervals,'numeric')==(b,b)
                r=len(plans(c[::-1])[0])
                assert exact(c,a,intervals,'late')==(r,r)
                result['orientation']+=1
    for m in range(1,4):
        for ix,c in enumerate(examples(m)):
            for geo,Q in [('ranges',ranges(2*m)),('sets',[tuple(i for i in range(2*m) if j>>i&1) for j in range(1,1<<(2*m))])]:
                result['examples'].append([c,geo,vals:=compare(c,3,Q)])
                assert vals==(m,m,2*m,2*m if ix else m+1), (c,vals)
    print(json.dumps(result,indent=2))
if __name__=='__main__':run()
