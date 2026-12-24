# From physical windows to an exact query budget

[Overview](../README.md) · [Executable examples](../examples) · [Replays](evidence.md)

## The problem

Let n ≥ 1 be the number of starts. Window i contains L consecutive slots starting at i, with L ≥ 1. The n + L − 1 readings x are hidden. A proposed schedule d obeys x(t) ≥ d(t) ≥ 0. Write sᵢ and cᵢ for the rolling sums of x and d. We want the largest sᵢ − cᵢ and the earliest start attaining it. The maximum of these affine functions is a max-plus, or tropical, expression. The argument needs only the order and addition laws.

A query selects a union of at most B inclusive raw-slot ranges, B ≥ 1. A window survives if every one of its slots is selected. The reply is the largest original sᵢ and its earliest surviving index, or empty. The underlying trace stays fixed. No other information is available.

## Why coverage decides the problem

Say a query **covers** i when i survives and cᵢ is maximal among survivors. If i is the true adjusted winner, every survivor t has

    sₜ − cₜ ≤ sᵢ − cᵢ    and    cₜ ≤ cᵢ.

Adding shows sₜ ≤ sᵢ. Equality forces equality in both comparisons, so t cannot be earlier than i. The query returns i. Reprice each returned winner at its own cost and take the best pair. A covering family must return the true winner somewhere. All its other candidates are genuine windows.

This is the algebra in [Cover.recoverWinner](../proof/Cover.lean). It explains why a mask can include windows that pay less than the targeted level.

## The lower bound survives adaptation

Start with x(t) = D + d(t), so all adjusted windows tie at LD. Suppose an adaptive algorithm stops with some i uncovered. Every query along that path either excludes i or retains a strictly higher charge. Define

    P(t) = 1 when t > i and t ≡ i (mod L), otherwise 0
    x′(t) = x(t) + ε · (P(t+1) − P(t)).

The net change to window r is ε · (P(r+L) − P(r)). Only i gains ε. Choose 0 < ε ≤ D, strictly smaller than any positive charge gap. Both traces meet the cuts. The replies and tie positions stay identical all along the path. A deterministic caller asks the same questions and returns the same answer, yet the adjusted peak value has increased. This proves coverage is necessary on that execution, even for value alone. Arbitrarily overlapping windows can realize the ambiguity.

[Adaptive.lean](../proof/Adaptive.lean) formalizes that replay argument on a finer integer grid. The lower bound assumes fine enough resolution. An unbounded amplitude buffer is allowed. Additional physical restrictions could exclude these histories.

## Why the formula has two terms

At one charge v, order its occurrences. Split only when a strictly higher charge intervenes. Each resulting block [a,b] has endpoints at v, and every intervening cost is at most v. A raw range [a,b+L−1] covers the occurrences in the block.

1. **Capacity.** Select the first occurrence in each of m blocks. Any single raw range containing two of these starts in a query that covers both would keep the intervening higher-cost window alive, because the second start’s full window also survives. Each report therefore covers first occurrences of at most B blocks. This forces ⌈m/B⌉ reports.
2. **Interference.** Draw [a,b+L] for every block. At any point z shared by h such closed intervals, choose a if z ≤ b and b otherwise. For any two of these blocks, the earlier one ends before the later starts, so its chosen endpoint is b. Both endpoints lie within L of one another. Their required raw windows overlap or abut. Selecting both keeps a higher cost between them alive. Thus h reports are necessary. The extra unit on the right endpoint matters even when the raw intervals merely touch.
3. **Sufficiency.** Take q = max(h, ⌈m/B⌉), with h now the maximum depth. Assign successive blocks cyclically to q reports. As both endpoints increase in order, two blocks q places apart cannot intersect after extension. If they did, all q+1 blocks between them, inclusive, would contain the later start. Every group therefore has raw runs separated by at least one missing slot, and has at most B runs. One query per group works.

A report can cover only its largest surviving charge. Sum q over distinct v. This is a reduction to bounded coloring of proper interval graphs. [Gardi, §2.2.1, Proposition 2.8 and Corollary 2.9](https://www.fredgardi.com/downloads/MES_I_Gardi.pdf#page=12) gives the coloring result and cyclic construction. [Capacity.lean](../proof/Capacity.lean) proves the packing and lower bounds within the reporting model.

## Reusing old reports

Let S consist of every start covered by at least one previously fixed report. For integer window charges define

    rᵢ = 2cᵢ + 1[i ∉ S].

For a missing start i, covering it under r is equivalent to covering it under c. A higher true charge remains a barrier, even if a previous report covered it. Equal charges now favor missing starts. Run the formula only on **odd** levels, keeping all intervening ranks for the split test.

This gives the minimum worst-case number of extra reports when old ranges are fixed in advance. The upper bound completes the cover. For the lower bound, put the old reports at the start of the decision tree. On the flat execution every missing start must be covered by a later query. Apply the capacity lower bound to those queries alone. [Repair.preserve, augment and minimum](../proof/Repair.lean) formalize this argument. Old reports may have used a different capacity. The bound applies to new requests.

A useful corollary is that if cᵢ ≤ cⱼ always implies eᵢ ≤ eⱼ, every complete inventory for c works for e. A nondecreasing relabeling can merge charge levels. It cannot split a tie. See `Repair.coarsen`. This is sufficient. An individual inventory may remain useful under more general changes.

**Given actual numbers**, let k be the best repriced observed winner with adjusted value W. If a report (M,j) includes i, it rules out i as an improvement when

    M − cᵢ < W    or    [M − cᵢ = W and (k ≤ i or i < j)].

The last clause uses earliest ties. If i < j, then sᵢ < M strictly. This is `Repair.eliminate`. Treat eliminated starts as settled in the odd-level construction. Cover the remainder, then recompute the best candidate. Any still-possible better winner must be returned by a new covering query. This yields a sufficient patch. We do not assert it is minimal for a particular transcript.

## When an ordinary peak is already known

Given the original winning pair (M,j), no start with cᵢ ≥ cⱼ can improve on j after adjustment. Sum the formula only for levels strictly below cⱼ. This is a worst case over possible M for that j. For a matching hard family in quarter units use reductions 4d and target sums

    sₜ = H + 4 min(cₜ,cⱼ) + 1[t = j].

The original winner is uniquely j. Its adjusted value is H+1. Lifting an uncovered lower-level sum by 2 leaves the global report and every masking higher winner unchanged, while the new adjusted peak is H+2. The isolated lifts above can synthesize prescribed relative rolling sums one coordinate at a time. A common large per-slot buffer provides feasibility. [Known.realize](../proof/Known.lean) constructs the traces, and [Capacity.optimalAfter](../proof/Capacity.lean) gives the budget result.

## Verification boundary

Run `python3 -IBS verify.py` from the repository root. Ten Lean 4.24.0 modules use the standard library, warnings as errors and axiom checks on the printed theorems. The [script](../verify-lean.sh) rejects proof placeholders and unexpected axiom reports.

* [Protocol](../proof/Protocol.lean) verifies the two-stage strategy, value-only bounds, decision-tree projection and half-unit lower bound. [Grid](../proof/Grid.lean) studies the separate [unit-resolution result](grid.md).
* [Tropical](../proof/Tropical.lean) and [Sharp](../proof/Sharp.lean) contain the earlier pattern bound for unrestricted masks. Their sweep and adversary use window ends and starts respectively. The current planner uses starts throughout.
* [Depth.Layer](../proof/Depth.lean) requires ordered, properly separated blocks with valid endpoints, complete level coverage and a witnessed maximum depth. The theorems take these certificates as hypotheses, with distinct and complete level lists. The proof of necessity quantifies over decision trees correct on the hard family. The fixed batch is an existence proof. Winner recovery is a separate lemma.
* Lean checks the integer arguments, with doubled or quadrupled units in the hard inputs. The continuous argument is given in prose. Deriving valid layers from all Python arrays, the complete Python implementation, the empirical results, and the cost of deploying a service are outside the formal proof.
* The lower bound may change for rounded answers, known hard amplitude limits, extra historical constraints, statistical promises, randomized error, separate winners per submitted range, or a service that can apply the cuts itself.
