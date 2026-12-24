"""Whole-unit experiment. This family is separate from the meter replays."""
from itertools import product
import peak
import minimax
import replay


def run(x,L):
    d=[t//L for t in range(len(x))]
    calls=[]
    s=minimax.rolling(x,L)

    def ask(ranges):
        [(a,b)]=ranges
        assert 0<=a<=b<len(x)
        r=minimax.replies(s,range(a,b-L+2))
        calls.append(dict(range=[a,b],reply=list(r)))
        return r

    result=peak.exact_grid(d,L,ask,unit_grid_confirmed=True)
    assert tuple(result)==replay.full(x,d,L)
    assert len(calls) in (len(s)//2,len(s)//2+1)
    return dict(window=L,cuts=d,readings=x,calls=calls,answer=result)


def check():
    exhaustive=games=0
    for m in range(1,4):
        for L in range(1,4):
            size=2*m+L-1
            for residual in product(range(3),repeat=size):
                run([r+i//L for i,r in enumerate(residual)],L)
                exhaustive+=1
    for m in range(1,6):
        for L in [1,2,4]:
            n=2*m
            size=n+L-1
            base=[i//L+1 for i in range(size)]
            worlds=[base]
            for k in range(m+1):
                i=0 if k==0 else 2*k-1
                change=-1 if k==0 else 1
                def p(t):
                    return int(t>i and (t-i)%L==0)
                worlds.append([v+change*(p(t+1)-p(t)) for t,v in enumerate(base)])
            assert all(v>=i//L for x in worlds for i,v in enumerate(x))
            every=[[i for i in range(n) if mask & (1<<i)] for mask in range(1,1<<n)]
            s=[minimax.rolling(x,L) for x in worlds]
            answers=[[minimax.replies(row,ids) for row in s] for ids in every]
            d=[i//L for i in range(size)]
            goals=[replay.full(x,d,L) for x in worlds]
            assert minimax.minimax(answers,goals)==m+1
            # Static staircase family of n+1 histories. A report can only
            # distinguish one neighboring pair of step positions.
            ramps=[[v+int(t>=i+L-1 and (t-i-L+1)%L==0)
                     for t,v in enumerate(base)] for i in range(n+1)]
            labels=[replay.full(x,d,L) for x in ramps]
            assert len(set(labels))==n+1
            for ids in every:
                rows=[minimax.replies(minimax.rolling(x,L),ids) for x in ramps]
                assert [i for i in range(n) if rows[i]!=rows[i+1]]==[max(ids)]
            games+=1
    for cuts,ok in [([0,1],False),([0,2],True),([0,1,2],True)]:
        try:
            peak.exact_grid(cuts,1,lambda q:None,unit_grid_confirmed=ok)
        except ValueError:
            continue
        raise AssertionError('grid guard')
    # A half-unit boundary. Original winner at 1 looks just like the
    # whole-unit case. Subtracting the winner's cost misses the true value.
    assert minimax.replies([3,4],[0,1])==(4,1)
    assert replay.full([3,4],[0,2],1)==(3,0)
    fixture=run([1+t//4 for t in range(103)],4)
    assert len(fixture['calls'])==51
    return dict(ternary_traces=exhaustive,hard_games=games,
                ramp_100=dict(fixed=100,adaptive=len(fixture['calls']),answer=fixture['answer']))
