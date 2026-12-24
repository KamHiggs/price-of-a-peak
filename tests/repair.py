"""Post-protocol investigation of reusing fixed reports across different cuts."""
from itertools import product
from collections import defaultdict
import peak
import minimax
import replay


def check_pair(cert, d, length, inventory):
    if cert['sufficient']:
        assert not cert['missing'] and cert['extra']==0 and 'witness' not in cert
        return
    w = cert['witness']
    assert w['cuts'] == [v*2 for v in d]
    a,b = w['worlds']
    assert a['reports']==b['reports'] and a['adjusted'][0]!=b['adjusted'][0]
    for world in [a,b]:
        y=world['readings']
        assert len(y)==len(d) and all(u>=v for u,v in zip(y,w['cuts']))
        assert replay.full(y,w['cuts'],length)==tuple(world['adjusted'])
        s=minimax.rolling(y,length)
        for runs,ans in zip(inventory,world['reports'],strict=True):
            selected=set(t for lo,hi in runs for t in range(lo,hi+1))
            ids=[i for i in range(len(s)) if all(t in selected for t in range(i,i+length))]
            r=minimax.replies(s,ids)
            assert (None if r is None else list(r))==ans


def games():
    count=0
    for n in range(1,6):
        for L in range(1,n+1):
            legal={b:minimax.actions(n,L,b) for b in [1,2]}
            for cuts in product((0,4),repeat=n):
                d=list(cuts)
                worlds=list(minimax.hard_worlds(d,L,None))
                sums=[minimax.rolling(x,L) for x in worlds]
                goals=[replay.full(x,d,L) for x in worlds]
                for b,cols in legal.items():
                    matrix=[[minimax.replies(s,m) for s in sums] for m in cols]
                    for ids,old in zip(cols,matrix):
                        # Even adjacent and overlapping intervals must be merged.
                        inventory=[[[i,i+L-1] for i in ids]]
                        cert=peak.audit(d,L,b,inventory)
                        check_pair(cert,d,L,inventory)
                        groups=defaultdict(list)
                        for i,r in enumerate(old):
                            groups[r].append(i)
                        price=max(minimax.minimax([[c[i] for i in g] for c in matrix],
                                                  [goals[i] for i in g]) for g in groups.values())
                        assert price==len(cert['patch'])==cert['extra']
                        assert all(len(q)<=b for q in cert['patch'])
                        assert peak.audit(d,L,b,inventory+cert['patch'])['sufficient']
                        count+=1
    return count


def adaptive_controls(d, L, B, old, answers, ask, truth):
    out=peak.refine(d,L,B,old,answers)
    if out['sufficient']:
        assert tuple(out['answer'])==truth
    else:
        assert out['answer'] is None
    need=set(out['missing'])
    ranks=[2*v+(i in need) for i,v in enumerate(peak.windows(d,L))]
    baseline=[ranges for v,ranges in replay.grouping(ranks,L,B,'first') if v%2==1]
    single=[[[i,i+L-1]] for i in sorted(need)]
    assert out['extra']==len(out['patch'])<=len(baseline)<=len(single)
    for patch in (baseline, single, out['patch']):
        ask.reset(B)
        extra=[ask(q) for q in patch]
        final=peak.refine(d,L,B,old+patch,answers+extra)
        assert final['sufficient'] and tuple(final['answer'])==truth
    return {'remaining_windows':len(single),'remaining_first':len(baseline),
            'remaining_cyclic':out['extra'],'no_more_needed':int(out['sufficient'])}


def random_caches():
    import random
    rng=random.Random(357)
    for k in range(1000):
        n=rng.randint(1,40)
        L=rng.randint(1,n)
        b=rng.randint(1,6)
        d=[rng.randint(0,8) for _ in range(n)]
        x=[v+(rng.randint(0,5) if k%3 else 0) for v in d]
        old=[[sorted(rng.choices(range(n), k=2)) for _ in range(rng.randint(0,4))]
             for _ in range(rng.randint(0,12))]
        ask=replay.Reporter(x,L)
        try:
            ask.reset(4)
            answers=[ask(q) for q in old]
            cert=peak.audit(d,L,b,old)
            check_pair(cert,d,L,old)
            truth=replay.full(x,d,L)
            ask.reset(b)
            assert tuple(peak.combine(d,L,b,old+cert['patch'],
                       answers+[ask(q) for q in cert['patch']]))==truth
            adaptive_controls(d,L,b,old,answers,ask,truth)
        finally:
            ask.conn.close()
    return 1000


def sequential_control(x,prev,d,ask,B,truth):
    """Two sequential peak-first calls with ordinary exact query memoization."""
    ask.reset(B)
    cache={}
    def memo(q):
        key=tuple(map(tuple,q))
        if key not in cache:
            cache[key]=ask(q)
        return cache[key]
    assert tuple(peak.adaptive(prev,4,B,memo))==replay.full(x,prev,4)
    initial=ask.calls
    saved=[list(map(list,q)) for q in cache]
    answers=list(cache.values())
    assert tuple(peak.adaptive(d,4,B,memo))==truth
    later=ask.calls-initial
    controls=adaptive_controls(d,4,B,saved,answers,ask,truth)
    return {'early_original':initial,'memo_early_extra':later,
            'refine_after_early':controls['remaining_cyclic']}


def changes():
    inputs={(name,mode):(x,d) for name,mode,x,d in replay.scenarios()
            if mode in ('spaced','varied')}
    out={}
    for source,dest in [('spaced','varied'),('varied','spaced')]:
        rows=out[source+'_to_'+dest]={}
        for (site,key),(x,d) in inputs.items():
            if key!=dest:
                continue
            y,prev=inputs[site,source]
            assert x==y
            assert [i for i,k in enumerate(prev) if k]==[i for i,k in enumerate(d) if k]
            ask=replay.Reporter(x,4)
            try:
                for B in [1,2,4,8,len(x)]:
                    row=rows.setdefault(str(B) if B<len(x) else 'all',defaultdict(int))
                    old=[q['runs'] for q in peak.plan(prev,4,B)['queries']]
                    fresh=[q['runs'] for q in peak.plan(d,4,B)['queries']]
                    ask.reset(B)
                    answers=[ask(q) for q in old]
                    assert tuple(peak.combine(prev,4,B,old,answers))==replay.full(x,prev,4)
                    cert=peak.audit(d,4,B,old)
                    check_pair(cert,d,4,old)
                    patch=cert['patch']
                    new=[ask(q) for q in patch]
                    truth=replay.full(x,d,4)
                    assert tuple(peak.combine(d,4,B,old+patch,answers+new))==truth
                    assert ask.calls==len(old)+len(patch)
                    ask.reset(B)
                    exact=[answers[old.index(q)] if q in old else ask(q) for q in fresh]
                    assert tuple(peak.decode(d,4,B,exact))==truth
                    assert cert['extra']==len(patch)<=ask.calls
                    row['cases']+=1
                    row['old_batch']+=len(old)
                    row['fresh_batch']+=len(fresh)
                    row['exact_match_misses']+=ask.calls
                    row['repair']+=len(patch)
                    ask.reset(B)
                    assert tuple(peak.adaptive(d,4,B,ask))==truth
                    row['fresh_early']+=ask.calls
                    for k,v in adaptive_controls(d,4,B,old,answers,ask,truth).items():
                        row[k]+=v
                    for k,v in sequential_control(x,prev,d,ask,B,truth).items():
                        row[k]+=v
            finally:
                ask.conn.close()
    return out


def check():
    for bad in [None, [None], [[[-1,1]]], [[[0,True]]], [[[0,2]]], [[[1,0]]]]:
        try:
            peak.audit([0,1],1,2,bad)
        except ValueError:
            continue
        raise AssertionError(bad)
    try:
        peak.combine([0,1],1,2,[[[0,1]]],[[2,1]])
    except ValueError:
        pass
    else:
        raise AssertionError('accepted insufficient coverage')
    assert peak.combine([1,0],2,2,[[],[[0,0],[1,1]]],[None,[3,0]])==[2,0]
    return dict(games=games(),random_caches=random_caches(),reuse=changes())


def offline():
    # The first history and its alternative are physically feasible at all settings.
    inventory=[[[0,3]],[[2,3]]]
    worlds=[[4,8,8,6],[7,8,8,6]]
    replies=[[16,1],[14,2]]
    settings=[]
    for a in range(5):
        d=[a,4,4,0]
        args=dict(cuts=d,length=2,capacity=2,inventory=inventory,replies=replies)
        row=peak.refine(**args)
        goals=[]
        for x in worlds:
            assert min(u-v for u,v in zip(x,d))>=0
            ask=replay.Reporter(x,2)
            try:
                ask.reset(2)
                assert [list(ask(q)) for q in inventory]==replies
                q=row['patch']
                goal=peak.refine(d,2,2,inventory+q,replies+[ask(r) for r in q])['answer']
                assert tuple(goal)==replay.full(x,d,2)
                goals.append(goal)
            finally:
                ask.conn.close()
        assert (goals[0]==goals[1])==row['sufficient']==(a>=2)
        assert row['extra']==int(a<2)
        settings.append(dict(cut=a,adjusted=goals,answer=row['answer'],patch=row['patch']))
    return dict(inventory=inventory,replies=replies,worlds=worlds,settings=settings)
