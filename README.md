# The Price of a Peak

**What is one follow-up worth?** Imagine a meter that will tell you the busiest hour in a period, but keeps the raw readings private. You know how much demand you plan to remove. Which hour would now reach the peak first?

![Whole units and window cuts 0 through 99. Fixed questions need 100 reports. Fifty paired questions and one possible tie check suffice with a follow-up. Half units need 100 either way.](assets/cover.png)

**Try it in 30 seconds.** Download and extract this repository. Open [index.html](index.html) locally, choose one extra meter report and switch the precision. GitHub displays the source. The game works offline.

[Green Door instructions](docs/green-door.md) · [Lean program](proof/Protocol.lean) · [Lower bounds](proof/Grid.lean) · [Empirical comparisons](docs/evidence.md) · [Agent interface](docs/interface.md)

## The extra cost of a timestamp

For 100 rolling windows, suppose the known reductions in their totals are exactly 0, 1, …, 99. Each question returns **one original maximum and the earliest window attaining it**. Compare the smallest number of reports guaranteed to work on every feasible history.

| Required answer | All questions chosen up front | Follow-ups allowed |
|---|---:|---:|
| Whole units, value alone | 50 | 50 |
| Whole units, value and first time | **100** | **51** |
| Half units allowed, even for value alone | 100 | 100 |

A customer who pays per report and needs a timestamp might benefit from a second round. A customer who pays for latency might prefer one batch. If the owner can calculate the adjusted result directly, one response suffices. **We have no measured customer savings.** In a separate test on recorded meter histories, a simple greedy method tied our fixed planner in all 925 settings.

## Give the program fewer questions

```sh
python3 -IBS challenge.py
echo '{"mode":"adaptive","ranges":[[0,2],[2,4],[4,6]]}' | python3 -IBS challenge.py --try
```

The second command returns two possible histories. All three reports match. Both new peaks are 2. One appears first at start 0 and one at start 1. Try your own queries in the [six-window game](docs/green-door.md). See [challenge.json](challenge.json) for a machine-readable example and [the full lab](lab.html) for other schedules.

## Why the number changes

Consider 2m windows where these totals are 0, 1, 2, …, 2m−1. Each report gives the original maximum and the earliest start attaining it. On an exact integer grid, a later winner leads by at least one. Its advantage can disappear after a one-unit larger cut, but it can only fall as far as a tie. That is enough to price a pair of windows from a single report. Submit one request per pair in parallel, then resolve the timestamp in the winning pair.

**Fixed batch, 2m. Adaptive, m+1.** These are worst-case optima for deterministic exact recovery on this family, for every window length. With fine enough readings both budgets are 2m. A rounded display does not certify an integer grid. [See the lower bounds and the counterexample](docs/grid.md).

This makes the case for a second round when each report is expensive and the rule fits. A fixed batch can still be faster over a slow connection. The [meter replays](docs/evidence.md) use different schedules and show **no advantage over a strong greedy control** in report count.

## What if the meter goes offline?

An agent can use an inherited set of reports to answer, identify a specific missing measurement, or exhibit two histories that prove why guessing can fail.

![Two meter histories agree on rolling totals of 12 and 16. Cutting four units from both middle slots leaves peaks of 8 and 10.](assets/peak.svg)

## Try a one-unit change

In a second example, the earliest original peak is the middle hour at 16. The last hour totals 14. The first is unknown. An hour spans two half-hour readings. Cut four units from each middle reading, then try cutting one or two units from the first.

```sh
python3 -IBS peak.py refine < examples/refine-1.json
python3 -IBS peak.py refine < examples/refine-2.json
```

| Cut from the first reading | What the agent can do | Why |
|---|---|---|
| 1 | Ask for slots 0–1 | Both illustrated histories peak at 10, but one peaks first and the other last. |
| 2 | Return `[10, 2]` offline | The first hour originally fell strictly below 16 or it would have won the tie. After a cut of six it must fall below 10. |

A one-unit change decides whether a disconnected system can finish the job. Try the [two histories](examples/offline.json) or move the slider in the lab.

## General schedules at fine resolution

A service stores a hidden series. Each request selects up to **B ranges of raw time slots** and returns **one original rolling maximum and its earliest start** over windows wholly inside their union. The caller knows a feasible schedule of reductions. The task is the new exact maximum and earliest start.

The scheduling ingredient comes from [Gardi’s bounded coloring result for proper interval graphs](https://www.fredgardi.com/downloads/MES_I_Gardi.pdf#page=12). For each distinct window reduction v, group starts at v into blocks, splitting only across higher reductions. Extend each block [a,b] to the closed interval [a,b+L] for window length L. Let mᵥ count the blocks and hᵥ be their greatest overlap at that level.

[**Minimum worst-case reports**](docs/proof.md)  ·  Q(B) = Σᵥ max(hᵥ, ⌈mᵥ / B⌉)

A fixed batch attains this count. Even a deterministic caller that chooses each question after seeing earlier answers can be forced to use that many. This assumes exact reports, sufficiently fine input resolution and no additional information. The [cached-report extension](proof/Repair.lean) gives the minimum guaranteed extra batch for a fixed inventory before seeing its values. Actual values can let you stop sooner.

The research question here is how physical windows, adaptive queries and inherited reports reduce to this calculation. Priority remains open.

## What happened on real readings?

We simulated changes on 37 site-months from two German properties. When changing between two plans on the same 16 time slots with a four-range request limit, we got these totals across 37 cases per direction.

| Plan change | First batch already on file | New calls after using report values | Ordinary peak-first cache, first + extra |
|---|---:|---:|---:|
| Equal cuts → varied cuts | 222 | **3** | 47 + **3** |
| Varied cuts → equal cuts | 773 | **0** | 50 + **0** |

**The simple cache tied the follow-up counts and cost less to populate.** Use it for these paired workloads if you can start from scratch. The reason to use the audit is to establish exactly what an arbitrary inherited set of reports guarantees, especially when there may be no second chance to ask.

* In 925 replay settings, greedy first fit on the same blocks tied cyclic scheduling every time. Six variants matched a full scan, including earliest ties.
* On a constructed stress case, cyclic scheduling required **33 reports versus 64** for first fit. Both sent 1,025 range pairs. This measures report count only.
* A service allowed to compute the adjusted result directly needs one response. Use that interface when available.

[Read the complete comparison](docs/evidence.md) · [Replay table](results/replay.csv) · [Reuse counts](results/repair.json) · [OPSD / CoSSMic data and attribution](data/README.md)

## Run or challenge it

Python 3.11+ with SQLite window functions. No Python packages required.

```sh
python3 -IBS peak.py plan < examples/plan.json
python3 -IBS peak.py decode < examples/decode.json
python3 -IBS peak.py audit < examples/inventory.json
python3 -IBS verify.py --python-only
python3 -IBS verify.py
```

Extract or clone into an empty directory. The checks reject extra files, including Finder metadata and Python caches. Save outputs outside the tree.

The last command also rebuilds ten modules with **Lean 4.24.0** and the standard library. Install that toolchain first, or set `LEAN` to its absolute executable path. The checks use local files and temporary build directories. [Verification scope and assumptions](docs/proof.md#verification-boundary).

For implementers, [peak.py](peak.py) is the planner, [tests/replay.py](tests/replay.py) is a working SQLite reporter, and [examples/repair.json](examples/repair.json) is a machine-readable ambiguity witness. A productive challenge is a smaller valid batch or an incorrect winner under the [exact contract](docs/interface.md).

## Research record

Kamden Higgs directed the research at Higgs AI. Codex developed the code and Lean proofs with AI-assisted critique from Claude Code, Gemini and Solara (ChatGPT). Review highlighted the precision condition, the missing value-only comparison and the need to verify the actual decision program. The program and new bounds appear in [Protocol.lean](proof/Protocol.lean). Python, the browser and the empirical comparisons have separate checks. Independent replication, priority and peer review remain open.

[Original protocol](docs/plan.md) · [Reuse follow-up](docs/repair-plan.md) · [Value-aware control](docs/refinement-plan.md) · [Citation metadata](CITATION.cff)

[Reuse and attribution](LICENSES.md) · MIT for code and Lean · CC BY 4.0 for original research materials · [OPSD and CoSSMic data credit](data/README.md)
