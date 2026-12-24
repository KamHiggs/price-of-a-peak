# A contract for software and AI agents

[Overview](../README.md) · [Source](../peak.py) · [Examples](../examples)

## Before using any answer

The caller must pin the exact data snapshot, slot origin, time zone, window length, units, reduction schedule version, tie convention and provider semantics. Check that every proposed cut is feasible. Only combine truthful reports from the **same original readings**. The caller is responsible for access control, authenticity, freshness, resource limits and the reduction feasibility promise. The prototype checks types, bounds and some consistency conditions. It cannot verify every assertion a remote party might make.

This is a local Python library with a JSON CLI. It has no model dependency, network integration or payment behavior. Do not expose it directly to untrusted traffic. The audit can materialize large lists of surviving starts.

## Requests and replies

Run `python3 -IBS peak.py COMMAND < INPUT.json`. A successful operation writes a JSON result. Invalid requests normally produce an error object on stderr and exit code 2.

* `cuts` is a nonempty list of nonnegative integers, one per raw slot. Use one consistent exact unit. `length` is a positive integer at most the list length. `capacity` is a positive integer limiting ranges per new request.
* One request is a list of inclusive zero-based raw ranges. Combine their union **before** forming full windows. A request such as `[[0,1],[2,3]]` includes the window spanning slots 1 and 2.
* The owner returns one `[original_window_sum, earliest_start]` per request. Use `null` only when no window survives. The owner never subtracts the cuts. The desired result is `[adjusted_sum, earliest_start]`. The index is measured in raw slots.
* `inventory` lists requests. `replies` is in that same order. Historical requests can have a different range count than the new limit.

| Command | Use | Example |
|---|---|---|
| `plan` | Make a fixed batch. Each query has a target cost and raw runs. Send only its runs. | [Request](../examples/plan.json) · [Batch](../examples/batch.json) |
| `decode` | Combine the planned replies, in order. Supply the same optional `original` pair as in planning. | [Input](../examples/decode.json) returns `[10,2]` |
| `audit` | Given only the inventory, test the all-histories guarantee. Return a minimum extra batch and an ambiguity witness when incomplete. | [Input](../examples/inventory.json) · [Output](../examples/repair.json) |
| `combine` | Require a structurally sufficient inventory and combine its replies. | [Repaired inventory](../examples/combine.json) |
| `refine` | Use actual reply values. If `answer` is null, request the patch, append both requests and their replies, then call again. | [Ask for one measurement](../examples/refine-1.json) · [Answer offline](../examples/refine-2.json) |

The `audit` witness uses two units per input unit, doubling the original cuts. Its two invented traces share answers **with each other**. They need not match any previously observed numerical replies. The witness describes a fine-resolution worst case. With stricter promises, another approach may need fewer reports.

For `refine`, `missing` lists starts the current bound did not rule out. There may be further implications of physically overlapping windows. Treat the returned patch as sufficient. The algorithm does not prove every requested measurement is necessary for that transcript.

## Python callbacks

Pass a trusted function `ask(runs)` returning the owner’s reply. For a general schedule use `peak.adaptive(cuts, length, capacity, ask)`. It requests the ordinary peak first unless supplied as `original`. For the separate whole-unit theorem use the opt-in function below only after confirming **exact integer measurements**, with no rounding or hidden fractions.

```python
import peak

length = 4
cuts = [t // length for t in range(103)]
readings = [c + 1 for c in cuts]
sums = peak.windows(readings, length)
requests = []

def ask(runs):
    [(lo, hi)] = runs  # exact_grid uses one contiguous range per report
    requests.append(runs)
    return max(((sums[i], i) for i in range(lo, hi-length+2)), key=peak.wins)

assert peak.exact_grid(cuts, length, ask, unit_grid_confirmed=True) == [4, 0]
assert len(requests) == 51
```

[The complete 51 replies](../examples/grid.json) are included. The first 50 requests can run concurrently. The example executes sequentially. A production client must account for latency and snapshot consistency across rounds.

## Reproduction

Run `python3 -IBS verify.py` for the offline numerical and formal checks. To also test the lab, optionally point `PLAYWRIGHT` to an existing playwright-core installation and `CHROME` to a local Chrome executable, then run `node tests/browser.cjs` and `node tests/challenge.cjs`. The optional browser checks run offline and do not install software.
