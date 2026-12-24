"""Independent small-instance decision game. The solver sees only a matrix
of oracle answers, legal actions and goal labels. No cost-level rules or
cover bounds enter the solver.
"""
from collections import defaultdict
from functools import lru_cache
from itertools import product


def rolling(data, length):
    return [sum(data[i:i+length]) for i in range(len(data)-length+1)]


def replies(s, ids):
    if ids:
        j = min(ids, key=lambda i: (-s[i], i))
        return s[j], j
    return None


def actions(n, length, cap):
    result = set()
    for mask in product((0, 1), repeat=n):
        if sum(b and not a for a, b in zip((0,)+mask, mask)) <= cap:
            valid = tuple(i for i in range(n-length+1) if all(mask[i:i+length]))
            if valid:
                result.add(valid)  # empty and duplicate actions reveal nothing
    return sorted(result)


def minimax(matrix, goals):
    @lru_cache(None)
    def depth(ids):
        if len({goals[i] for i in ids}) <= 1:
            return 0
        best = len(ids)
        for column in matrix:
            groups = defaultdict(list)
            for i in ids:
                groups[column[i]].append(i)
            if len(groups) > 1:
                worst = max(depth(tuple(child)) for child in groups.values())
                best = min(best, 1+worst)
        assert best < len(ids), "worlds cannot be distinguished"
        return best
    return depth(tuple(range(len(goals))))


def hard_worlds(d, length, prior_id):
    # Independently reconstruct raw traces by solving consecutive differences.
    c = rolling(d, length)
    if prior_id is None:
        targets = c
        lifts = range(len(c))
    else:
        targets = [min(v,c[prior_id]) + (j==prior_id) for j,v in enumerate(c)]
        lifts = [j for j,v in enumerate(c) if v<c[prior_id]]
    # A common uniform buffer keeps every cut physically feasible.
    for idx in [None, *lifts]:
        raw = [0]*(length-1)
        for i,t in enumerate(targets):
            raw.append(t + 2*(i==idx) - sum(raw[i:]))
        y = [r+10*len(d)**2 for r in raw]
        assert all(x>=z for x,z in zip(y,d))
        yield y


def experiment(planner):
    cases = worlds = columns = 0
    for n in range(1,7):
        for length in range(1,n+1):
            masks = {b:actions(n,length,b) for b in [1,2,3]}
            for d in product((0,4),repeat=n):
                ids = tuple(range(n-length+1))
                for j in [None,*ids]:
                    data = list(hard_worlds(d,length,j))
                    original = [rolling(x,length) for x in data]
                    goals = [replies(rolling([s-z for s,z in zip(x,d)],length),ids) for x in data]
                    prior = None
                    if j is not None:
                        prior = replies(original[0],ids)
                        assert prior[1]==j and all(replies(s,ids)==prior for s in original)
                    for b,legal in masks.items():
                        matrix = [[replies(s,m) for s in original] for m in legal]
                        optimum = minimax(matrix,goals)
                        ans = planner(list(d),length,b,prior)
                        assert optimum == ans['calls'], (n,length,d,j,b,optimum,ans)
                        cases += 1
                        worlds += len(data)
                        columns += len(matrix)
    return dict(games=cases,world_entries=worlds,action_columns=columns)
