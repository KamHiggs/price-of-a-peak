The Price of a Peak | Kamden Higgs, Higgs AI LLC
Exact Query Costs for Repriced Range Maxima

These files accompany the paper. They extend the separately archived
software v0.1.0. No data, account or third-party Python package is needed
for the new finite checks. Run in this directory using Python 3.11 or
later with assertions enabled. Commands below assume a POSIX shell.

  python3 -IBS orders.py > orders.json
  python3 -IBS check.py extended > games.csv
  python3 -IBS check.py variants > variants.csv
  python3 -IBS check.py crosscheck
  python3 -IBS check.py physical
  python3 -IBS check.py diagnostic > discovery.json

Each CSV should have 549 rows plus its header. Failures raise exceptions.
The first computes the four optima in Theorem 1, comparing all subsets
using reply partitions, hitting sets and exact adaptive decision trees.
The time columns require both the value and earliest start. The second
computes value alone for Section 9 under two alternative disclosures.
Alphabet 2 or 3 counts allowed adjusted window sums. A common offset can
be removed without changing any reply partition. Charges list the window
deductions in start order. The 549 cases consist of 428 binary and 121
ternary games, with overlapping schedules across the two classes.

The second solver uses intervals, explicit batch enumeration and a direct
recursion. It checks 80 of the cases through four starts. The physical
checks include 885720 enumerated residual-slot traces, 15008 constructed
cases and 1000 seeded checks. These are simulated exact-data problems.
The diagnostic deliberately repeats the initial overgeneralization of
the unrestricted bound to two possible values. Expect 50 mismatches
out of 121. This is the motivation for the final parity formula.

Arbitrary orders
Run orders.py for 480 small exact games. There are 120 price strings over
0,1,2 of lengths 1 through 4, two bands and two query families. For the
adaptive pair we check inequalities, not a conjectured optimum. The 240
interval settings include two value-only disclosure controls. Twelve
additional games compare both orders in Theorem 5 for m in 1,2,3 over
three allowed values and both query families. Counts can overlap.
"geometry" counts 21844 price strings over 0..3 of lengths 1 through 7.
Here the stack is checked against every interval for coverage and dual
packing. This does not enumerate decision trees on all 21844 schedules.
"boundary" checks the exact slot test on 1452 cases and simulates 524
nested traces on m in 1,2,3,7,50 with L in 1,2,5,37. At L=2 and H=0
the binary counterexample requires two reports, verified by enumeration.
Restricted tests use full set plus singletons for n=3..7 on binary values.
The numeric-only two-window test checks the pair separately from the value.

The monotone CSV cases begin at price 0. Binary inputs include all gap
strings over 0,1,2 of lengths 0..5 plus length 6 over 1,2. Ternary cases
include lengths 0..4 over 0,1,2. The second solver restricts to intervals
through four starts. Neither simulation counts nor proof checks measure
commercial savings.

Lean component
Two files use only Lean 4.24.0 and its standard library.
  lean -DwarningAsError=true Nested.lean
  lean -DwarningAsError=true Charge.lean
Expect 13 and 7 axiom reports. Nested.adaptiveLower and everyWinner give
the adaptive obstruction in Section 6 on total vectors. A nonempty query
may be any subset. Charge.dominates, recovers, flat_unchanged_iff and
step_unchanged_iff check the local cover arguments in Section 4. These
use supplied reports. The counting and path algorithm are paper proofs.

Levels.lean uses the earlier code, available separately.
Get the versioned software ZIP from https://doi.org/10.5281/zenodo.25609398
or https://github.com/KamHiggs/price-of-a-peak/releases/tag/v0.1.0
Use the release asset price-of-a-peak-0.1.0.zip, SHA-256
25b8ba717fe15a389a54ce6727d8c5bdf79ac2d4f1b8a978742d53f61f1614e5
The auto-generated repository archive is different. Extract separately.
Set KIT to the absolute path of the extracted price-of-a-peak directory.
Use Lean 4.24.0. No Mathlib or package resolution is required.

  (cd "$KIT" && python3 -IBS verify.py)
  (
    set -eu
    work=$(mktemp -d)
    for mod in Sharp Cover Depth Adaptive; do
      cp "$KIT/proof/$mod.lean" "$work/"
    done
    cp Levels.lean "$work/"
    cd "$work"
    export LEAN_PATH="$PWD"
    for mod in Sharp Cover Depth Adaptive Levels; do
      lean -DwarningAsError=true -o "$mod.olean" "$mod.lean"
    done
  )

Expected output includes ten axiom reports for Levels. No placeholder
axioms are needed. The first command tests only the earlier release.
The second builds the four dependencies and the new file in a temporary
directory. A lean executable installed by a toolchain manager must still
resolve to 4.24.0 outside the kit directory.

Proof map
* Levels.adjacent checks the one-unit arithmetic in Section 7.
* Levels.realize proves the sufficient variation bound of Lemma 2.
* Levels.fixedLower counts distinct obligations for a fixed transcript.
* Levels.hidden and Levels.charge preserve indistinguishable transcripts.
* Levels.valueLower and Levels.pivotLower count queries for exact decisions.
* Levels.pivotCount and Levels.tailCount are the component arithmetic.
* Levels.latestLower checks the flat-path implication in Section 9.
  Numeric-only algorithms can ignore the supplied latest witness.

Levels inherits raw-slot subsets from Adaptive. The paper proves
the lower bounds even for arbitrary subsets of starts. The formal results
require supplied witnesses, order and correctness hypotheses. The full
strategy, construction of the selected levels and assembly of Theorem 1
are paper arguments. The finite searches are separate software checks.

The following notice applies to material from the v0.1.0 software.
MIT License

Copyright (c) 2026 Higgs AI LLC

Permission is hereby granted, free of charge, to any person obtaining a copy of this software and
associated documentation files (the "Software"), to deal in the Software without restriction, including
without limitation the rights to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is furnished to do so, subject to the
following conditions:

The above copyright notice and this permission notice shall be included in all copies or substantial
portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR IMPLIED, INCLUDING BUT NOT
LIMITED TO THE WARRANTIES OF MERCHANTABILITY, FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO
EVENT SHALL THE AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER LIABILITY, WHETHER
IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM, OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE
USE OR OTHER DEALINGS IN THE SOFTWARE.
