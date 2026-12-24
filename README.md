# The Price of a Peak
### Exact Query Costs for Repriced Range Maxima

[Kamden Higgs](https://orcid.org/0009-0008-4644-6274) · Higgs AI LLC · Preprint v1 · 24 December 2026

[Read the paper](price-of-a-peak.pdf) · [Preprint DOI](https://doi.org/10.5281/zenodo.25612864) · [Reproduce the results](source/anc/README.txt) · [Six-window challenge](https://github.com/KamHiggs/price-of-a-peak/releases/download/paper-v1/order.html)

**When is a follow-up worth 49 reports?** A service tells you the largest original rolling sum in a range and the first time it occurred. You know how much to deduct from each window. If you also need the first time the adjusted peak occurred, the order of those deductions can determine the cost.

| Same 100 deductions in two orders | Peak alone | Peak and time, fixed batch | Peak and time, adaptive |
| --- | ---: | ---: | ---: |
| Sorted pairs | 50 | 100 | **51** |
| Nested pairs | 50 | 100 | **100** |

For each j from 0 to 49 use 4j and 4j + 1. Sort the prices, or put the multiples of four in descending order followed by the others in ascending order. These are exact deterministic worst-case report counts for these schedules under the paper’s integer assumptions. The separation holds even if a report can cover an arbitrary subset. It does not estimate savings in money or runtime.

### Try to break it

Download **order.html** and open it offline. Pick any subset of six windows. After each report, look for two histories that still fit all your answers. In the nested example, a window that never won can hide a change in the answer. Section 6 shows why this persists at any size.

### Check the proof

Use Python 3.11+ and Lean 4.24.0. From the source/anc directory run

    python3 -IBS orders.py
    python3 -IBS check.py crosscheck
    lean -DwarningAsError=true Nested.lean
    lean -DwarningAsError=true Charge.lean

[Nested.lean](source/anc/Nested.lean) checks the adaptive lower bound on window totals. The lifting argument for overlapping windows and the band theorems are written proofs. [Full instructions](source/anc/README.txt) include the dependency for Levels.lean, counterexamples to the original binary conjecture and how to repeat the finite checks.

**Open question.** What is the exact adaptive cost for arbitrary price order? The paper solves the fixed pair and value problems for arbitrary order, gives a linear scan for interval plans and proves the adaptive result for nondecreasing prices and the nested family.

### How to cite and reuse

Higgs, Kamden (2026). *The Price of a Peak: Exact Query Costs for Repriced Range Maxima*. Version 1. Zenodo. https://doi.org/10.5281/zenodo.25612864

This AI-assisted preprint has not been peer reviewed. The manuscript describes the roles of the author and AI systems. The [earlier software](https://doi.org/10.5281/zenodo.25609398) and its separate historical replay have their own record. That replay tied first fit in 925 settings.

© 2026 Higgs AI LLC. The manuscript, prose and original figures use [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). Python, Lean and interactive code use the [MIT license](LICENSE-MIT). The companion source archive follows the same split.
