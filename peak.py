"""A query planner for rolling sums. Integer units, zero-based inclusive slots.

python3 peak.py plan   < examples/plan.json
python3 peak.py decode < examples/decode.json

No dependencies, file access or network calls in the planner. The owner must
return one original (maximum window sum, earliest start) for each union.
"""
from collections import defaultdict
from itertools import accumulate
import json
import sys


def require(ok, message):
    if not ok:
        raise ValueError(message)


def windows(slots, length):
    """All full-window totals, in start order."""
    prefix = list(accumulate(slots, initial=0))
    return [b-a for a, b in zip(prefix, prefix[length:])]


def wins(pair):
    return pair[0], -pair[1]


def levels(costs):
    """For each price, split its occurrences only on a strictly higher price."""
    groups, stack = defaultdict(list), []
    for i, price in enumerate(costs):
        while stack and stack[-1] < price:
            stack.pop()
        if stack and stack[-1] == price:
            groups[price][-1][1] = i
        else:
            stack.append(price)
            groups[price].append([i, i])
    return groups


def overlap(blocks, length):
    """Find maximum depth of [first,last+L] and a witnessing coordinate."""
    left = depth = point = 0
    for right, (start, _) in enumerate(blocks):
        while blocks[left][1] + length < start:
            left += 1
        active = right-left+1
        if active > depth:
            point, depth = start, active
    return depth, point


def validate_reply(reply, costs, original=None):
    require(isinstance(reply, (list, tuple)) and len(reply) == 2 and
            all(type(t) is int for t in reply), "expected [total, start]")
    total, start = reply
    require(0 <= start < len(costs) and total >= costs[start], "infeasible report")
    if original is not None:
        require(wins(reply) <= wins(original), "report beats original peak")
        if start == original[1]:
            require(total == original[0], "inconsistent value for original winner")


def parameters(cuts, length, capacity, original):
    require(isinstance(cuts, list) and all(type(d) is int and d >= 0 for d in cuts),
            "cuts must be a list of nonnegative integers")
    require(type(length) is int and 1 <= length <= len(cuts), "invalid window length")
    require(type(capacity) is int and capacity >= 1, "capacity must be positive")
    costs = windows(cuts, length)
    if original is not None:
        validate_reply(original, costs)
        require(original[0] >= max(costs), "peak below scheduled reductions")
    return costs


def emit(v, blocks, length, capacity, queries, bounds):
    depth, x = overlap(blocks, length)
    need = max(depth, (len(blocks)+capacity-1)//capacity)
    bounds.append(dict(cost=v, blocks=len(blocks), depth=depth,
                       witness=x, calls=need))
    for color in range(need):
        runs = [[a, b+length-1] for a, b in blocks[color::need]]
        queries.append(dict(cost=v, runs=runs))


def plan(cuts, length, capacity, original=None):
    """Compile a static batch. No measurements needed except optional prior."""
    costs = parameters(cuts, length, capacity, original)
    queries, bounds = [], []
    for v, blocks in sorted(levels(costs).items()):
        if original is not None and v >= costs[original[1]]:
            break
        emit(v, blocks, length, capacity, queries, bounds)
    return dict(calls=len(queries), bounds=bounds, queries=queries)


def check_report(reply, query, length, costs, original):
    validate_reply(reply, costs, original)
    def inside(i):
        return any(a <= i and i+length-1 <= b for a, b in query['runs'])
    require(inside(reply[1]), "reported start outside allowed windows")
    if original is not None and inside(original[1]):
        require(tuple(reply) == tuple(original), "missing included original winner")


def decode(cuts, length, capacity, replies, original=None):
    """Rebuild the plan and combine truthful ordered replies. No authentication."""
    batch = plan(cuts, length, capacity, original)
    costs = windows(cuts, length)
    require(isinstance(replies, list) and len(replies) == batch['calls'],
            "need one reply per planned query, in order")
    candidates = [] if original is None else [original]
    for q, reply in zip(batch['queries'], replies):
        check_report(reply, q, length, costs, original)
        candidates.append(reply)
    return list(max(((s-costs[i], i) for s, i in candidates), key=wins))


def adaptive(cuts, length, capacity, ask, original=None):
    """Stop when the remaining upper bound is strict. Count the initial
    peak request if the caller did not already have it.
    """
    costs = parameters(cuts, length, capacity, original)
    if original is None:
        original = ask([[0, len(cuts)-1]])
    batch = plan(cuts, length, capacity, original)
    height, j = original
    best = (height-costs[j], j)
    for q in batch['queries']:
        if height-q['cost'] < best[0]:
            break
        reply = ask(q['runs'])
        check_report(reply, q, length, costs, original)
        s, i = reply
        best = max(best, (s-costs[i], i), key=wins)
    return list(best)


def normalize(runs, size):
    require(isinstance(runs, list), "report must be a list of ranges")
    for r in runs:
        require(isinstance(r, list) and len(r)==2 and all(type(t) is int for t in r)
                and 0 <= r[0] <= r[1] < size, "invalid inclusive range")
    merged = []
    for a,b in sorted(runs):
        if merged and a <= merged[-1][1]+1:
            merged[-1][1] = max(merged[-1][1], b)
        else:
            merged.append([a,b])
    return merged


def audit(cuts, length, capacity, inventory):
    """Certify a fixed collection of reports or find a minimum repair.

    Only report ranges are given. The guarantee ranges over all possible
    original answers at fine precision for the same cuts and hidden trace.
    """
    costs = parameters(cuts, length, capacity, None)
    require(isinstance(inventory, list), "inventory must be a list of range lists")
    covered = set()
    masks = []
    for runs in inventory:
        merged = normalize(runs,len(cuts))
        ids = [i for a,b in merged for i in range(a,b-length+2)]
        masks.append(ids)
        if ids:
            top = max(costs[i] for i in ids)
            covered.update(i for i in ids if costs[i] == top)
    out = patch_plan(costs, length, capacity, covered)
    missing = out["missing"]
    if missing:
        i = missing[0]
        def potential(t):
            return int(t>i and (t-i)%length==0)
        def world(lift):
            x = [2*d+1+lift*(potential(t+1)-potential(t)) for t,d in enumerate(cuts)]
            s = windows(x, length)
            replies = [list(max(((s[j],j) for j in ids),key=wins)) if ids else None
                       for ids in masks]
            net = max(((v-2*costs[j],j) for j,v in enumerate(s)), key=wins)
            return dict(readings=x, reports=replies, adjusted=list(net))
        out['witness'] = dict(units_per_input_unit=2, cuts=[2*d for d in cuts],
                              lifted_start=i, worlds=[world(0),world(1)])
    return out


def patch_plan(costs, length, capacity, covered):
    missing = [i for i in range(len(costs)) if i not in covered]
    # Match Repair.rank. Keep higher intervening barriers even if covered.
    ranks = [2*v + (i not in covered) for i,v in enumerate(costs)]
    queries, bounds = [], []
    for rank, blocks in sorted(levels(ranks).items()):
        if rank % 2:
            emit(rank//2, blocks, length, capacity, queries, bounds)
    out = dict(sufficient=not missing, missing=missing, extra=len(queries),
               bounds=bounds, patch=[q['runs'] for q in queries])
    return out


def refine(cuts, length, capacity, inventory, replies):
    """Use the actual replies. Return an exact answer or one sufficient patch."""
    costs = parameters(cuts, length, capacity, None)
    require(isinstance(inventory, list), "inventory must be a list of range lists")
    require(isinstance(replies, list) and len(replies)==len(inventory), "wrong report count")
    candidates, reports = [], []
    for runs,reply in zip(inventory, replies):
        merged = normalize(runs, len(cuts))
        if not any(b-a+1>=length for a,b in merged):
            require(reply is None, "expected null for an empty selection")
            continue
        check_report(reply, {'runs':merged}, length, costs, None)
        s,i = reply
        candidates.append((s-costs[i], i))
        reports.append((merged,s,i))
    ruled = set()
    if candidates:
        value, k = max(candidates, key=wins)
        for runs,s,j in reports:
            for a,b in runs:
                for i in range(a,b-length+2):
                    bound = s-costs[i]
                    if bound < value or (bound == value and (k<=i or i<j)):
                        ruled.add(i)
    out = patch_plan(costs, length, capacity, ruled)
    out['answer'] = [value,k] if out['sufficient'] else None
    return out


def combine(cuts, length, capacity, inventory, replies):
    """Decode a fixed sufficient inventory. Never merge different snapshots."""
    cert = audit(cuts, length, capacity, inventory)
    require(cert['sufficient'], "insufficient coverage, run audit and append the patch")
    return refine(cuts, length, capacity, inventory, replies)['answer']


def exact_grid(cuts, length, ask, *, unit_grid_confirmed):
    """Two rounds for 2m starts with c[i]=i. Use only on an exact unit grid.

    The meter must certify integer original sums in these units, with no
    rounding. Receiving integer-looking values alone is insufficient.
    """
    require(unit_grid_confirmed is True, "exact grid must be confirmed")
    costs = parameters(cuts,length,1,None)
    require(len(costs)%2==0 and costs==list(range(len(costs))), "need a 2m ramp")
    def report(i,count):
        runs=[[i,i+length+count-2]]
        reply=ask(runs)
        check_report(reply,dict(runs=runs),length,costs,None)
        return reply
    heights=[]
    for i in range(0,len(costs),2):
        s,j=report(i,2)
        heights.append((s-j,i,j))
    height,i,j=max(heights,key=lambda row:(row[0],-row[1]))
    if i==j:
        return [height,j]
    first,_=report(i,1)
    require(first-i<=height, "inconsistent single-window reply")
    return [height,i if first-i==height else j]


def cli():
    try:
        if len(sys.argv) != 2 or sys.argv[1] not in ('plan', 'decode', 'audit', 'combine', 'refine'):
            raise ValueError("usage: python3 peak.py plan|decode|audit|combine|refine < input.json")
        command = dict(plan=plan, decode=decode, audit=audit, combine=combine, refine=refine)[sys.argv[1]]
        def fields(items):
            obj = dict(items)
            require(len(obj) == len(items), "duplicate JSON field")
            return obj
        request = json.load(sys.stdin, object_pairs_hook=fields)
        result = command(**request)
        print(json.dumps(result, indent=2))
    except (ValueError, TypeError) as exc:
        print(json.dumps(dict(error=str(exc))), file=sys.stderr)
        return 2
    return 0


if __name__ == '__main__':
    raise SystemExit(cli())
