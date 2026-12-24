"""Replayable tests, including the tie, capacity and adjacency boundaries."""
import random
import peak
from replay import full, Reporter, grouping



def greedy_gap(m):
    # A plateau with isolated dips and a final cluster. Construct actual cuts
    # instead of assuming the window sums can vary independently.
    length=2*(m-1)
    p=m*(m-1)*(length+1)
    dips=set(range(0,p,length+1)) | {p+2*t for t in range(m)}
    shape=[int(i not in dips) for i in range(p+length+1)]
    d=[0]*length
    for i,(a,b) in enumerate(zip(shape,shape[1:])):
        d.append(d[i]+b-a)
    offset=-min(d)
    d=[t+offset for t in d]
    c=peak.windows(d,length)
    assert c==[x+offset*length for x in shape]
    greedy=list(grouping(c,length,m,'first'))
    pl=peak.plan(d,length,m)
    assert len(greedy)==2*m and pl['calls']==m+1
    assert sum(len(r) for _,r in greedy)==sum(len(q['runs']) for q in pl['queries'])==m*m+1
    return dict(capacity=m,slots=len(d),first=len(greedy),cyclic=pl['calls'],ranges=m*m+1)


def examples():
    cuts=[0,4,4,0]
    p=dict(cuts=cuts,length=2,capacity=2)
    batch=peak.plan(**p)
    cases=[]
    for x in ([4,8,8,4],[4,8,8,6]):
        ask=Reporter(x,2)
        ask.reset(2)
        try:
            answers=[list(ask(q['runs'])) for q in batch['queries']]
            assert ask([[0,1],[2,3]])==(16,1)  # bridge survives
            assert ask([[0,0],[2,2]]) is None
        finally:
            ask.conn.close()
        got=peak.decode(**p,replies=answers)
        assert tuple(got)==full(x,cuts,2)
        cases.append(dict(readings=x,answers=answers,adjusted=got))
    assert cases[0]['answers'][::2]==cases[1]['answers'][::2]
    assert cases[0]['adjusted']!=cases[1]['adjusted']
    return {'plan':p,'batch':batch,'decode':dict(p,replies=cases[1]['answers']),
            'two-worlds':dict(request=p,queries=batch['queries'],worlds=cases,
             same_query_indices=[0,2],decisive_query_index=1,
             contract='Zero-based inclusive raw ranges. Take union before forming windows. One [sum, earliest start] per query. All values in integer units.')}


def random_checks(count=3000):
    rng=random.Random(3500)
    advantages=0
    for trial in range(count):
        n=rng.randint(2,90)
        L=rng.randint(1,min(12,n))
        B=rng.randint(1,8)
        d=[rng.randrange(rng.choice([2,3,6])) for _ in range(n)]
        x=[v+(0 if trial%5==0 else rng.randrange(7)) for v in d]
        sums=[sum(x[t:t+L]) for t in range(n-L+1)]
        def ask(runs):
            assert len(runs)<=B
            kept={t for a,b in runs for t in range(a,b+1)}
            return max(((s,i) for i,s in enumerate(sums)
                       if all(k in kept for k in range(i,i+L))),key=peak.wins)
        orig=ask([[0,n-1]])
        truth=full(x,d,L)
        c=peak.windows(d,L)
        greedy=len(list(grouping(c,L,B,'first')))
        for given in [None,orig]:
            batch=peak.plan(d,L,B,given)
            answers=[ask(q['runs']) for q in batch['queries']]
            assert tuple(peak.decode(d,L,B,answers,given))==truth
            assert tuple(peak.adaptive(d,L,B,ask,given))==truth
            if given is None:
                assert batch['calls']<=greedy
                advantages+=batch['calls']<greedy
    return dict(random_cases=count,strict_batch_improvements=advantages)


def malformed():
    p=examples()['decode']
    bad=[{'length':0},{'cuts':[-1]},{'capacity':False},{'capacity':0},
         {'original':[0,1]},{'replies':[]},{'replies':[[12,1],[14,2],[16,1]]},
         {'replies':[[12,0],[0,2],[16,1]]},{'length':5},{'cuts':[0,True]}]
    for change in bad:
        try:
            peak.decode(**(p|change))
        except ValueError:
            continue
        raise AssertionError(change)
    return len(bad)
