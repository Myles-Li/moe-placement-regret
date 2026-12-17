# MoE placement regret from pairwise co-activation

If two selected experts live on the same device, a dispatcher can send the token there once. Now delete the lists of four experts and keep every pair count. Can a better placement algorithm always make up for the missing lists?

On one table of 32 equally loaded experts, **any fixed layout** can cost at least **19/24 of an extra destination per token** relative to an optimizer that sees the full routes. This means that for each layout some compatible workload forces the gap. The workload can differ across layouts. Earlier work already showed that pair counts can miss changes and can rank layouts incorrectly. Here the adversary covers every balanced layout for a single table.

[Paper](paper.pdf) · [Typst source](paper.typ) · [Lean map](FORMAL.md) · [Exact verifier](verify.py)

## Results and boundaries

Four devices hold equal numbers of experts without replication. Each token activates four distinct experts. Count one visit per occupied device, including local service. The deterministic rule sees the exact labelled pair table, is allowed unlimited computation, and fixes a layout once. The comparator knows the entire route distribution.

| Scope | Guaranteed minimax interval or exact value |
| --- | --- |
| Worst case over all capacities | 19/24 to 0.999999 |
| Worst case on 16 experts | 264/365 to 9/10 |
| Weighted 16-expert table | 264/365 deterministic (exact) |
| Two-half 16-expert table | 2/3 deterministic and 1/2 randomized |
| Specific 32-expert table | 19/24 to 8/9 deterministic and 29/64 randomized |

Randomized guarantees average over one independent placement draw against a fixed law. On the simpler 16-expert table and the 32-expert table, maximizing the exact raw pair score can lose a whole visit. The exact worst-case constants remain open. Version 1.3 supplies an explicit rule for 16 experts with worst loss exactly 9/10. The table used to attain that loss has value only 3/5 under optimal play. Version 1.2 adds an exactly solved weighted table on sixteen experts, refuting the guess of 2/3 for that size. Version 1.1 raised the lower bound by allowing parity checks on three endpoints as well as four. It also adds the uniform strict upper bound, checking 2,010 residual overlap matrices. The finite 32-expert result is computer-assisted. The source files check it without an LP solver. Lean covers a different, overlapping subset of results.

Visits alone cannot predict distributed speed, accuracy or traffic on the busiest link. On the public last-layer data studied here, selecting among the same eight layouts by full-log visits sometimes hurt on later tokens. Allowing new swaps gave a small average improvement. These are comparisons of fitted layouts on a four-device replay, with shared held-out tokens and unequal search budgets.

## Use a pair table

Run these examples from the package directory. They use the standard Python library.

```sh
python -B plan16.py
python -B risk.py --tolerance 0.85
```

* For an actual table run `python -B plan16.py input.json`. Use a JSON object with key `counts`, a symmetric 16 by 16 array of nonnegative integer co-occurrence counts with zero diagonal. Give all counts in the same units. A route increments both entries of each unordered pair. The script computes the layout in ID order using device numbers 0 through 3. The returned `regret_upper` is a sufficient guarantee in additional destinations per token. The two block optimizations are exact. They implement a bounded-regret rule, which need not be minimax for the given table.
* With a full log run `python -B plan16.py --full log.json`. Supply a JSON object with key `routes`, a nonempty list of lists of four distinct integers from 0 through 15. This computes a **global** optimum for that empirical log using additive device costs. It is a separate comparator and never runs inside the pair-only decision.
* For any number of experts starting at four, run `python -B risk.py input.json --tolerance 0.9`. Include both `counts` and `layout` with the latter an array of device numbers, one per expert. Device sizes may differ by at most one. As a minimal example use `{"counts":[[0,1,1,1],[1,0,1,1],[1,1,0,1],[1,1,1,0]],"layout":[0,1,2,3]}`. It certifies zero regret. The built-in 32-expert example instead gives 8/9. At tolerance 0.85 its answer is inconclusive. A failed certificate does not show that a deployment is bad.
* The guarantee assumes realizable counts. Input checks catch some errors but cannot establish realizability. Use one consistent layer, population and period. Exact bounds concern the empirical table and every law with those probabilities. Treat drift, link costs, source locations and device load separately. For unequal capacities see Appendix F for the specific ranges covered by strict bounds.

## Run the exact checks

Use the release root as the working directory. Python 3.10+ and a C++17 compiler suffice. On Windows use a Visual Studio x64 developer shell with MSVC. On other systems install a C++ compiler accessible as c++ or set CXX to its executable path. No network access, GPU, external data, numerical library, or optimization solver is needed.

```sh
python -B check.py
```

The script verifies SHA256SUMS, builds cover.cpp in a temporary directory, and passes the outstanding cases to verify.py. Expect 1,617,398 descriptions, 4,635 deferred cases, 3,118 exceptional classes, and a minimum exceptional mean of 67/24 against 2. The labelled multiplicity is 99,561,092,450,391,000. The 16-expert direct check covers all 2,627,625 unlabelled placements. crosscheck.py checks the affine plane, incidence graphs, and the randomized lower construction.

For the smallest independent examples run `python -B crosscheck.py`. To inspect the two stages separately on Unix-like systems run the following.

```sh
c++ -O2 -std=c++17 cover.cpp -o cover
./cover > uncovered.txt
python -B verify.py uncovered.txt
python -B identity.py
python -B strict.py
```

### Certificate format

Experts are numbered 8i + 2a + s with pool i, twin index a and endpoint s. In the gzip-compressed ASCII file exceptions.gz, each line starts with 32 device digits. Each following field has four letters (ASCII code minus 65 gives the expert ID, including the six characters after Z) and a positive decimal weight. Normalize by the sum of the weights on that line. Average each route over independent swaps inside equally colored twins. The comparator uses device a. The code verifies every pair, balance, score and membership in the required classes. The search that proposed the weights used a linear program on routes of comparator occupancy 22, folding equivalent endpoints and trying several twin numberings. The witnesses themselves are the reproducible proof input.

## Weighted 16-expert table

Run python -B table16.py to check the exact value 264/365 in Appendix D. The file table16.json contains thirteen route laws (an axis comparator index and a sparse list of route indices with integer multiplicities), five dual price vectors (a denominator and signed numerators) and 635 distinct representative layouts. Routes and pairs are in lexicographic combination order with zero-based indices. The four axis comparators use the two independent choices of coordinate in each half. The verifier checks that orbit multiplicities give every one of the 63,063,000 labelled placements. Each dual inequality is checked on all 1,820 possible routes.

## The 16-expert placement rule

`capacity4.py` checks Appendix E on every overlap between a pair winner and a competitor. The 42 nontrivial classes and the identity class cover all 63,063,000 labelled competitors. In `r4upper.json` a record is an overlap matrix followed by a list of positive integer weights paired with inequality codes. A layout-dependent code also includes the indices of four blocks in lexicographic order among all four-subsets, and where needed, four local price codes. The certificate checks every route using exact arithmetic after orbit averaging.

`tight.py` checks the exact loss of the implemented rule. In `tight.json` the first entry is an indexed sparse log in the format of table16.json. The second maps each competitor above the cutoff to a denominator and signed pair prices. The third is the log attaining 9/10. The two uses of the log are checked separately. The proof of the table optimum 3/5 reuses the 635 representatives of table16.json. These certificates were found with numerical linear optimization and rational reconstruction. The checks do not depend on numerical tolerances.

## Strict upper bound

The paper gives a strict, very small improvement on one for **all** capacities. In particular, the worst cost of a rule that always maximizes co-located pairs cannot be the exact answer to the minimax question, even as a supremum. The proof is computer-assisted. It is independent of the lower-bound tables.

* `identity.py` checks the six-type price inequalities, the sampling correction and the two polynomial identities in Appendix C. It uses exact interpolation.
* `filter.py` uses rational arithmetic to screen overlap matrices. For capacities at least 32 it verifies strict positivity of five polynomials in a Bernstein basis. For smaller capacities 5 through 31, the nine crossing tests leave 2,010 overlap matrices.
* `strict.py` checks an explicit dual certificate on each survivor, using only Python integers and fractions. Run it from this folder. It checks the large-size polynomials, every move, every surviving route shape, and equality of the lists of required and supplied matrices. The Lean file Strict.lean verifies several independent ingredients of this proof.
* The gzip file `upper.gz` has one JSON line per matrix. A record is `[sizes,[moves,dual]]`. Cells are row-major. A move is `[price,type_string,moved_counts,weight]` with price index 0 or 1. Type 0 can split into 0 and 4. Type 3 can split into 3 and 5. Each dual entry is `[6*cell+sign,coefficient]`. Signs 0–2 refer to the row block and 3–5 to the column block, in the order used in C.1. Empty entries are zero. Nonnegative combinations of moves and signed linear combinations of the six approximate marginal identities were found by numerical linear programming. No floating-point comparisons are used to accept a certificate. An empty route list means the support restriction alone is contradictory.

## Lean and PDF

With Elan and Lake, prepare the pinned dependencies in a fresh checkout. Downloads can be large. If these dependencies are already built and on LEAN_PATH, skip preparation and run `python -B check.py lean lean`. The default launcher is lake env lean.

```sh
lake update
lake exe cache get
python -B check.py lean
```

The check uses one worker. See [FORMAL.md](FORMAL.md) for individual hypotheses and gaps. In particular the elementary one-visit upper bound and the 16-expert two-half adverse direction have passing Lean proofs. The 32-expert enumeration and parts of the improved upper bounds are outside Lean.

To rebuild the PDF use Python package typst 0.15.2 (embedded compiler 0.15.1).

```sh
python -B -c "import typst; typst.compile('paper.typ',output='rebuilt.pdf',ignore_system_fonts=True)"
```

## Optional public data replay

Get [rowstride's v1 supplement](https://rstation.ai/api/v1/papers/sparse_moe_2/versions/1/supplement) for [rStation sparse_moe paper 2](https://rstation.ai/problems/sparse_moe/papers/2) separately and keep it as a ZIP. Its SHA-256 is `7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e`. No upstream script runs. Only the routes and heldout_routes arrays for the three top-4 runs are read. The check was run with Python 3.13 and NumPy 2.3.2.

```sh
python -B check.py replay supplement.zip
```

replay.py produces replay.csv. Each row has a fitted assignment and integer totals on 2,048 calibration and 65,536 later tokens. Peak is the maximum number of expert calls on one device. Moved is relative to the pair winner under the best renaming. recount.py independently recounts all rows with Python sets and verifies pair local optimality. sample.py produces sample.csv. Divide fit_excess_sum by 256 × 2,048 and test_change_sum by 256 × 65,536. These are excess over the best candidate on calibration data and change relative to pair search on later tokens. Resampling uses the same draws for both estimators. risk_replay.py writes risk.csv with exact certificates and the row-only baseline on those same calibration fits. test_risk.py compares the estimates with exhaustive results on 69,678 small placements across synthetic logs. No reported result requires training a model.

## Attribution and licenses

Suggested attribution is *MoE Placement Regret, v1.3.0, Minimax Regret in Top-4 Expert Placement from Pairwise Co-Activation*, followed by the original release URL when available. Preserve existing credits and notices and identify modifications. The paper gives prior work and the AI assistance disclosure. The fresh four-device results are derived from rowstride's public data, credited above. This package does not redistribute the input archive.

* Original Python files, cover.cpp, Lean sources, build settings and executable snippets are covered by the [MIT license](LICENSE-MIT). Retain its copyright and permission notices with substantial copies.
* Original paper text, source, PDF, tables, README and FORMAL.md are covered by [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The same grant applies to any rights held by the contributors in the selection and presentation of the original witness, upper-bound certificate and numerical files. No claim is made to ownership of mathematical facts, checksums or third-party material.
* External references, routes, software, and fonts retain their own terms. Embedded subsets of Libertinus Serif and New Computer Modern Math retain the SIL Open Font License and GUST Font License respectively. See the [Typst assets notices](https://github.com/typst/typst-assets/blob/main/NOTICE). Python, NumPy, Lean, Mathlib and Typst are separate dependencies. No third-party licenses are replaced by these grants.
