# Evidence, baselines and limits

[Research guide](../README.md) · [Lean and proof scope](proof.md) · [Whole-unit theorem](grid.md) · [Data attribution](../data/README.md)

The whole-unit result is a theorem on a specific schedule. This page asks what survives when we use different schedules on recorded grid imports. The source readings are real. The proposed changes and the restricted reporting service are simulated.

## Protocol and ledger

We had seen these sites before writing the [initial plan](plan.md). The [cache experiment](repair-plan.md) followed the first replay. We wrote the [value-aware follow-up](refinement-plan.md) after observing that static repairs could cost more than a fresh adaptive run. We added ordinary memoization as a stronger control after seeing the value-aware results. The [integer ramp](grid.md) arose during review of an assumption. All follow-ups are exploratory.

| Check | Scope | Outcome |
|---|---|---|
| Decision-tree solver | 8,064 small games with and without a free original report | All matched the planned minimum |
| Inventory solver | 3,676 small games with a previously observed report | All matched the proposed extra budget |
| Seeded schedules | 3,000, with and without a free original report | All answers agreed with full scans. Cyclic beat block first fit in 166 fixed batches |
| Seeded caches | 1,000, including empty and overlapping ranges | Repairs, value checks and feasible witness checks passed |
| SQL replay | 185 plans × 5 capacities × 6 variants | All 5,550 adjusted peak and earliest-start checks passed |
| Schedule changes | 37 site-months × 2 directions × 5 capacities | All 370 settings agreed with full scans |
| Separate integer-grid tests | 10,647 ternary traces and 15 hard-family games | All passed |

The [small solver](../tests/minimax.py) sees actions, reply partitions and goal labels. It searches adaptive decisions on finite hard families. The first study enumerates binary cuts of 0 or 4 on one through six slots, every length and possible prior start, with B=1,2,3. The [cache solver](../tests/repair.py) uses one through five slots, B=1,2 and every distinct nonempty old action at that capacity. The random generators are diagnostics. Neither the small games nor agreement on generated examples proves general correctness.

## How the replay works

[Open Power System Data / CoSSMic](https://data.open-power-system-data.org/household_data/2020-04-15/) supplies 37 complete site-months from two German properties, 108,192 quarter-hour differences, with 5,074 interpolation flags retained. [Full transformation and license](../data/README.md). Each within-month four-slot window represents an hour. No tariff, bill, production API or customer savings are modeled.

Each schedule changes 16 slots. The original four shapes are consecutive, spaced 12 slots apart, eight pairs separated within each pair by two slots and between pairs by 12, and varied amounts on the spaced positions. For each shape the placement maximizes the minimum available import, preferring the latest tie among eligible placements. The first three remove half that minimum. The varied schedule applies seeded thousandths of it. This retrospective selection sees raw readings. The planner receives only the resulting schedule.

The targeted schedule uses the original peak start to pick its time of day on the eight nearest eligible UTC days, then removes 250 Wh there and two slots later. Feasibility is checked separately. This deliberately stresses peak changes. The 37 sites-by-month entries repeat the same two properties. Capacities, methods and schedules are paired conditions, never independent samples.

[SQLite reporter](../tests/replay.py) precomputes exact integer sums locally, merges queried ranges, then returns one winning pair. The reference independently subtracts cuts from raw slots and scans every rolling sum. Counts include initial global queries in peak-first mode. A static batch can be parallelized. Adaptive calls may require multiple network rounds.

## Main replay results

The simple baseline groups contiguous runs with the same reduction. The stronger first-fit baseline can span lower reductions and assigns each block to the first legal group. Cyclic uses the same blocks and the proven group count. For early stopping, all three start with the ordinary peak and stop once remaining levels cannot tie the best result. Only a **strict** bound is used for that stop.

| Ranges per call | Constant runs | Block first fit | Cyclic | First fit early | Cyclic early |
|---:|---:|---:|---:|---:|---:|
| 1 | 3,996 | 2,923 | 2,923 | 247 | 247 |
| 2 | 2,364 | 1,883 | 1,883 | 201 | 201 |
| 4 | 1,624 | 1,439 | 1,439 | 185 | 185 |
| 8 | 1,254 | 1,217 | 1,217 | 177 | 177 |
| Unlimited | 1,032 | 1,032 | 1,032 | 169 | 169 |

These are **totals across 148 plans**. Only 16 changed the peak value or earliest ID. At four ranges per call, cyclic sent 2,923 range pairs in 1,439 static requests versus 247 pairs in 185 peak-first requests. The encoded range lists alone took 34,501 and 2,579 bytes respectively. These exclude replies, protocol overhead, authentication, computation and latency.

In the separate 37 targeted plans, all 37 peak pairs changed. In order of increasing capacity, first fit and cyclic cost 703, 407, 259, 185 and 148 reports in batch mode, and 631, 367, 235, 169 and 132 reports with early stopping. The more difficult schedule sharply reduced the benefit of early stopping.

[Full counts](../results/summary.json) · [Each replay](../results/replay.csv) · [Stress constructions](../results/constructions.json)

## Cached reports and the strongest control

At B=4, we switch between the two schedules on the same 16 spaced positions. Each number totals calls across 37 site-months. The first five rows reuse or compare against a complete static first batch. The final rows start from a cheaper sequential first pass.

| Reports | Equal → varied | Varied → equal |
|---|---:|---:|
| First static batch | 222 | 773 |
| Second static batch from scratch | 773 | 222 |
| Extra if only identical static queries can be reused | 588 | 37 |
| Extra guaranteed by structural repair, before values | 551 | 0 |
| Extra with actual values, first fit or cyclic | 3 | 0 |
| Second plan alone, fresh peak-first | 50 | 47 |
| First plan, peak-first | 47 | 50 |
| Extra using peak-first and an ordinary exact-request cache | 3 | 0 |
| Extra using value-aware repair on that same first history | 3 | 0 |

Varied-to-equal collapses all positive window charges to the same level because the edited positions are farther apart than the window length. An inventory covering all the varied charges therefore suffices after the collapse. In reverse, 36 of 37 cases needed no more measurements once replies were available. The remaining 12 possible starts fit in three reports. Simple memoization matched the follow-up cost across **every** capacity. Caching the first batch purely to save on the second would be an expensive choice here. [All reuse controls](../results/repair.json)

## Where first fit loses

The [constructed family](../tests/checks.py) has capacity m, length 2(m−1), and two window reduction levels. At the lower level there are m(m−1) isolated starts spaced L+1 apart followed by m starts spaced two apart within L. Higher starts occupy the gaps. Solve for actual slot cuts by consecutive differences and add a common offset to make them nonnegative.

First fit fills m−1 reports, then needs m more for the final cluster. Cyclic spreads all m² lower blocks across m reports. Both methods need one additional report for the higher level. The totals are 2m and m+1, both with m²+1 requested range pairs. The code checks m from 2 to 32. This comparison concerns two **fixed** packing algorithms. The [integer ramp result](grid.md) instead compares the best possible fixed and adaptive budgets, under different assumptions.

## Related work and the open question

* [Gardi, §2.2.1, pp. 12–13](https://www.fredgardi.com/downloads/MES_I_Gardi.pdf#page=12) gives the bounded proper-interval coloring formula and cyclic construction. We use this existing result.
* A useful parallel is [unit-demand valuation, Definition A.2](https://timroughgarden.org/papers/priceeq.pdf#page=18). Treat a start as an item and its reduction as a price. The target maximizes value minus price. Our query also reveals an earliest index, and overlapping windows restrict which item values are feasible. The analogy alone gives no query bound.
* [Tsiamis and Maragos](https://arxiv.org/abs/1801.09850) connect exact max-plus sparsity to covering. [Rewriting aggregate queries using views](https://arxiv.org/abs/cs/0011024) addresses reuse of aggregate information. [Fagin, Lotem and Naor](https://research.ibm.com/publications/optimal-aggregation-algorithms-for-middleware--1) study stopping from bounds under a different access model.
* [Oracle’s rolling demand documentation](https://docs.oracle.com/en/industries/utilities/meter-solution-cloud-service/2610/mscs-user-guides/d1_ag_usage_rollingdemand.html) provides an application analogue. We have not verified a provider with precisely the assumed union-of-ranges service. If the site can reprice locally, it can send the answer directly in one response.

A targeted search of max-plus sparsity, interval scheduling, aggregate views, adaptive maxima and reweighting did not establish priority for the specific separation. We welcome prior art on this exact oracle and its discrete variant. A practical next test needs an independently chosen workload, an actual service contract, request and response bytes, latency, and a comparison to a local aggregate computed at the owner.
