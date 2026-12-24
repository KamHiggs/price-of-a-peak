# The value of one follow-up on a whole-unit meter

[Overview](../README.md) · [Program](../proof/Protocol.lean) · [Lower bounds](../proof/Grid.lean) · [Executable example](../examples/grid.json) · [Counts](../results/grid.json)

## Result

Take exactly 2m rolling windows for m ≥ 1, any length L ≥ 1 and any request capacity B ≥ 1. The original slot readings are integers. The window that starts at i loses exactly i units, beginning with 0. A query returns the greatest original surviving sum and its earliest start. We require the adjusted maximum **and** earliest start. The caller gets no free prior reports.

| Exact integer inputs on this schedule | Worst-case number of reports |
|---|---:|
| Every query chosen before receiving answers | 2m |
| Later queries may depend on answers | m + 1 |

For 100 starts the exact budgets are 100 and 51. The same inputs, outputs and service rules apply to both rows. The gain is in the number of reports. The second approach can require waiting for a response before making one more request.

This family is physically consistent. Use slot cuts d(t) = ⌊t/L⌋. The first L cuts are zero and advancing a window adds exactly one net unit to its reduction. The upper method works whenever the window cuts form this ramp. The lower constructions use this explicit schedule. Readings have no upper cap.

## Why two rounds suffice

Query the two windows starting at 2p and 2p+1 together for every p. One raw range [2p, 2p+L] does exactly this. If the earlier window wins, it stays ahead. If the later one wins, it must lead by **at least one integer unit**. Its extra reduction costs exactly one, so its adjusted value is still at least the other value. In both cases a reply (M,j) gives the adjusted pair maximum M−j.

Choose the earliest pair attaining the largest such value. If the earlier member won the raw comparison, return it. Otherwise ask for the earlier member alone. If it ties after adjustment, it wins the time tie. That final check is necessary because the original report may establish the value while hiding its earliest location.

## Why no adaptive method guarantees fewer

Start with x(t) = d(t)+1. Then sᵢ = i+L. All adjusted sums tie at L and the first win is at 0. Consider m+1 alternative histories.

* Alternative 0 lowers the original window sum at 0 by one. The earliest winner changes.
* Alternative k for 1 ≤ k ≤ m raises only the sum at 2k−1 by one. The peak value changes.

Each change is feasible on actual slots. Add or subtract the consecutive differences of the [isolated periodic potential](proof.md#the-lower-bound-survives-adaptation) at the desired start. The one-unit buffer keeps every cut feasible.

On the base path a nonempty reply at j can distinguish **at most one** alternative. Lowering the first can matter only if j=0. Raising an odd start i can matter only when j=i or j=i+1. A later winner has at least two units of lead. An earlier winner means the raised window did not survive. Thus the only possible alternative index for j is ⌊(j+1)/2⌋. Empty reports distinguish none.

Fewer than m+1 reports leave some alternative untested. Every reply then replays unchanged, even if later questions depend on earlier answers. The true answer differs. This argument allows arbitrary subset masks.

## Why a fixed batch needs all 2m

For each i from 0 through 2m, construct a history with adjusted sums L before i and L+1 from i onward. Add one unit to the base slots at i+L−1, i+2L−1, and so on. Every window beginning at or after i contains exactly one such pulse. All earlier windows contain none.

Neighboring histories i and i+1 differ only at window i. Their correct outputs differ, including the final pair, where the peak value changes. The original sums strictly increase along every history. Therefore every query always reports its last surviving start. To distinguish the two neighboring histories, some fixed query must end at i in window coordinates. One report can have only one last survivor. All 2m are needed. Asking for each window alone achieves that count.

## Where it breaks

If the original readings can be fractional, consider two length-one windows with values 1.5 and 2, cut by 0 and 1. The later window wins the original comparison. Its repriced value is 1, yet the true maximum is 1.5. A meter that rounds its answers to integers also fails the exact-grid contract. Never infer the grid from the display.

The [fine-resolution bound](proof.md) requires 2m reports on the ramp even for adaptive callers, since all levels are different. An exact integer promise changes the information in an earliest-winner report. Requiring the timestamp also matters. For value alone, the first m pair replies already suffice on the integer grid. To prove m necessary, keep the m odd-window alternatives in the adaptive lower bound and omit the change at zero. Each now changes the value, and each report still distinguishes at most one. Thus the earliest timestamp adds m to the fixed budget and one to the adaptive worst case. The difference between the two budgets is m−1.

The reporting rule itself matters. If a meter returns the **latest** tied winner for [10,10] with cuts [0,1], the later winner reprices to 9 while the first still scores 10. The same problem occurs with a rounded reading. A known cap can also rule out the lower-bound histories. For instance, if every slot is capped at exactly its required cut, feasibility determines every reading.

## Scope of verification

[Grid.lean](../proof/Grid.lean) proves the ramp identity, the legal interval geometry, the pair formula and recovery given the earliest best pair, realizability of the adversarial histories, and the two lower bounds. The adaptive lower bound asks even a yes/no decoder to distinguish the base answer from all alternatives. The static proof uses preservation of a peak predicate under unchanged replies. [Protocol.lean](../proof/Protocol.lean) assembles the actual upper strategy. Python serialization, callbacks and the browser are tested separately.

| Declaration | What Lean checks |
|---|---|
| Protocol.fixed_batch | All histories with nonempty replies have the same predetermined m pair queries. The legal pair queries always have a survivor. |
| Protocol.scan_ok | Scan all pairs and retain the earliest best one on every legal reply path. |
| Protocol.exact | For every positive m and L, every integer sum vector yields the correct adjusted peak and first time in m or m+1 reports. Every request is legal with one range and admits a reply. |
| Protocol.bridge | Project the output into the same integer-valued tree type used for the lower bound. At least one run exists and every run satisfies the proven postcondition. |
| Protocol.height_only and Protocol.height_lower | The first m reports give a maximizing witness and value. Even distinguishing a larger peak from the baseline needs m. |
| Protocol.half_lower | On the doubled grid the baseline needs n reports even for height. It specializes Adaptive.necessary to the ramp and its individual lifts. |

The input x to the program specification denotes rolling sums. The decision program sees only oracle replies. It serializes a batch in a predetermined order. Parallel execution is an implementation option. The n singleton upper bound at fine precision is immediate by direct observation. The Python opponent also tests 29,458 distinct cheaper sets of single intervals in the six-window challenge, separately for the fixed and adaptive families.

[tests/grid.py](../tests/grid.py) checks 10,647 traces with residuals 0, 1 or 2 for m and L from 1 through 3. It solves 15 hard-family games for m from 1 through 5 at lengths 1, 2 and 4, allowing every nonempty subset of starts. It checks the neighboring-step argument on those subsets, the fractional boundary in half units, and the 100-window example. These are constructed tests. No meter savings estimate follows.
