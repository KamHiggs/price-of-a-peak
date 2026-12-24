# Green Door · Reproduce the result

[Overview](../README.md) · [Challenge](../challenge.json) · [Paper argument](grid.md) · [Lean program](../proof/Protocol.lean)

## 30 seconds · try to break it

Open `index.html` in a browser from the extracted folder. No network, login, meter or model is required. Switch the whole-unit example to **peak value only** and then **half units**. The comparison changes from 100 vs 51 to 50 vs 50 to 100 vs 100. These are mathematical worst cases. The illustration is separate from the recorded-data replay.

Try the six-window game. Ask for window 2 and the two possible histories still agree. Ask for window 0 and the original meter reads 2 in one history and 1 in the other. Both histories end up with a peak of 2. One reaches it first at start 0, the other at start 1. The downloadable JSON records both histories. The browser computes the sums and winners locally. It does not run Lean.

## One minute · challenge your own plan

From the root folder, use Python 3.11+ with the standard library. The first command checks the example against the implementation. The others ask for a witness against proposed queries. They take data only.

```sh
python3 -IBS challenge.py
echo '{"mode":"adaptive","ranges":[[0,2],[2,4],[4,6]]}' | python3 -IBS challenge.py --try
echo '{"mode":"fixed","ranges":[[0,1],[1,2],[2,3],[3,4],[4,5]]}' | python3 -IBS challenge.py --try
```

* Use inclusive raw slot ranges [lo,hi] in 0…6, with lo < hi. Each entry requests one original peak. Starts run from lo through hi−1. All replies and final answers in JSON use `[value, earliest_start]`. Lean uses named parameters or start then value.
* **fixed** tests adjacent step histories for a preselected batch. **adaptive** tests a path against the flat history. Simulate your deterministic policy on raw slots [1,1,2,2,3,3,4], then submit the ranges it chose on that path. A second history with identical replies forces the same choices. The fixed-mode witness alone cannot refute an adaptive policy.
* A **counterexample** has identical replies and different correct answers. **inconclusive** means these witnesses did not break the plan. It never certifies a strategy. An invalid request exits with code 2. This small opponent accepts at most 32 single-range requests. The lower proofs permit arbitrary masks.
* To challenge the general result, exhibit an admissible history where the algorithm fails or a cheaper strategy correct on **all** feasible histories under the same reporting contract. Include the cuts, precision, slot values, ordered queries and exact replies. Please use synthetic data.

## Independent replay

Before running downloaded code, inspect it and compare the archive digest with a reference obtained independently from the distributor. On macOS, use `shasum -a 256 ARCHIVE.zip`. On Linux, use `sha256sum ARCHIVE.zip`. A checksum beside the download can detect transmission mistakes. It cannot authenticate its own source. No automatic installation is needed.

```sh
python3 -IBS verify.py --python-only
python3 -IBS verify.py
```

The second command includes the first and needs POSIX sh and Lean **4.24.0** installed locally. Set `LEAN` to an absolute path to the actual executable to avoid a toolchain manager download. Both runs check the file list, so use a fresh extraction without editor files or caches. Both runs require Python's SQLite with window functions. Expect 29,458 cheaper six-window query sets, 10,647 constructed traces, 15 finite games and 925 replay settings. See the [data notes](../data/README.md) for provenance. The full log should show `Protocol.exact` and finish successfully. Check the process exit code.

For an optional JSON receipt use a fresh unmodified extraction. Supply the SHA-256 of [MANIFEST.sha256](../MANIFEST.sha256) retained separately at release time. The receipt covers the file set before and after a replay, excluding Git metadata and the manifest itself. Write outputs outside the tree. Remove `--lean` for a receipt that explicitly marks the formal rebuild as skipped.

```sh
python3 -IBS receipt.py --pin "$MANIFEST_DIGEST" --lean > ../receipt.json
```

Exit 0 and `status=reproduced` record this run only. A changed file, extra file, wrong pin or failed check yields a nonzero exit. The local helper assumes a trusted interpreter, verifier and stable directory. A self-check compares against the local manifest. Only the receipt accepts an independent pin. It does not sandbox code, validate authorship or attest the machine.

## Read the boundary

[Theorem and counterexamples](grid.md) · [Formal scope](proof.md#verification-boundary) · [Competing methods](evidence.md) · [Agent interface](interface.md). The web page illustrates a result. The replay checks software against examples and data. The proofs establish statements within a mathematical model. Deployment value needs separate measurement.
