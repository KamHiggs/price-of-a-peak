"""Check each cheaper set of contiguous questions on the six-window game."""
from itertools import combinations
import json
from pathlib import Path
import challenge as game
import minimax


def check():
    base = Path(__file__).resolve().parents[1]
    encoded = (base/'index.html').read_text().split('const data=',1)[1].split(';\n',1)[0]
    assert json.loads(encoded)==game.fixture()==json.loads((base/'challenge.json').read_text())
    probes = list(combinations(range(7),2))
    total = 0
    for mode,bound in [('fixed',6),('adaptive',4)]:
        for length in range(bound):
            for ranges in combinations(probes,length):
                result = game.challenge(dict(mode=mode,ranges=list(map(list,ranges))))
                a,b = result['worlds']
                assert result['status']=='counterexample'
                assert a['answer']!=b['answer'] and a['replies']==b['replies']
                for w in (a,b):
                    residual = [s-d for s,d in zip(w['slots'],game.CUT,strict=True)]
                    assert min(residual)>=0
                    original = minimax.rolling(w['slots'],2)
                    assert w['original']==original
                    assert list(minimax.replies(minimax.rolling(residual,2),range(6)))==w['answer']
                    assert [list(minimax.replies(original,range(i,j))) for i,j in ranges]==w['replies']
                total+=1
        full = [[i,i+1] for i in range(6)]
        assert game.challenge(dict(mode=mode,ranges=full))['status']=='inconclusive'
    for bad in (None,{},dict(mode='adaptive',ranges=[[True,2]]),
                dict(mode='fixed',ranges=[[1,1]]),dict(mode='other',ranges=[])):
        try:
            game.challenge(bad)
        except ValueError:
            continue
        raise AssertionError('bad request accepted')
    return total
