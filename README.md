# Top-4 MoE expert placement from pair and triple counts

If two selected experts live on the same device, a dispatcher can send the token there once. Now delete the lists of four experts and keep every pair count. Can a better placement algorithm always make up for the missing lists?

On one table of 32 equally loaded experts, **any fixed layout** can cost at least **19/24 of an extra destination per token** relative to an optimizer that sees the full routes. This means that for each layout some compatible workload forces the gap. The workload can differ across layouts. [MoEAtlas](https://openreview.net/forum?id=ZLsVILQZCN) and [rowstride](https://rstation.ai/problems/sparse_moe/papers/2) already showed that pair counts can miss changes or rank layouts incorrectly. Here the adversary covers every balanced layout for a single table.

**What changes if we save all triples?** Globally minimizing a score based on these counts guarantees **at most 1/4 of an extra visit** per token. The upper bound uses a classical [Galambos inequality](https://www.ism.ac.jp/editsec/aism/pdf/043_2_0261.pdf#page=19). For the lower bound we take two copies of the parity example in MoEAtlas, Appendix D.5.4, and prove that even mixing their experts across four devices cannot avoid the loss. This is a different information model. The two pair-only constants remain open.

**How much space would it take to keep the routes?** For 2,048 tokens selecting four of 64 experts, we can retain each set in token order in 4,935 bytes, including support for reading any one of 16 aligned 128-token blocks in 310 bytes. If only whole-log totals matter, a 2,489-byte histogram retains every route frequency. Using that histogram for prefix decisions can change the winner.

[Paper](paper.pdf) · [LaTeX source](paper.tex) · [Rebuild the PDF](BUILD.md) · [Lean map](FORMAL.md) · [Exact verifier](verify.py) · [Route packing](route_codec.py)

**v1.6.1** typesets the same study as an independent preprint in the official JMLR style. The proofs, certificates, data and experimental results are unchanged. The numbered entries in Section 11 retain the reference order of v1.6.0.

## Results and boundaries

Four devices hold equal numbers of experts without replication. Each token activates four distinct experts. Count one visit per occupied device, including local service. The deterministic rule sees only the indicated exact labelled table, is allowed unlimited computation, and fixes a layout once. The comparator knows the entire route distribution.

| Scope | Guaranteed minimax interval or exact value |
| --- | --- |
| Pairs, worst case over all capacities | 19/24 to 0.999999 |
| Pairs, worst case on 16 experts | 264/365 to 9/10 |
| Pairs, weighted 16-expert table | 264/365 deterministic (exact) |
| Pairs, two-half 16-expert table | 2/3 deterministic and 1/2 randomized |
| Pairs, specific 32-expert table | 19/24 to 8/9 deterministic and 29/64 randomized |
| Triples, global score minimization at any capacity | At most 1/4 extra visit per token |
| Triples, two parity pools at 16 experts | Every fixed layout can be forced to spend at least 32 visits against 28 in 16 requests. Mixed loss 1/8 on this table |

Randomized guarantees average over one independent placement draw against a fixed law. On the simpler 16-expert table and the 32-expert table, maximizing the exact raw pair score can lose a whole visit. The worst randomized value over triple tables is open. Version 1.3 supplied an explicit rule for 16 experts with worst loss exactly 9/10. The table used to attain that loss has value only 3/5 under optimal play. Version 1.2 added an exactly solved weighted table on sixteen experts, refuting the guess of 2/3 for that size. Version 1.1 raised the lower bound by allowing parity checks on three endpoints as well as four. It also added the uniform strict upper bound, checking 2,010 residual overlap matrices. The finite 32-expert result is computer-assisted. The source files check it without an LP solver. Lean covers a different, overlapping subset of results.

Visits alone cannot predict distributed speed, accuracy or traffic on the busiest link. On the public last-layer data studied here, selecting among the same eight layouts by full-log visits sometimes hurt on later tokens. Allowing new swaps gave a small average improvement. These are comparisons of fitted layouts on a four-device replay, with shared held-out tokens and unequal search budgets.

## Independent reads and scoring in v1.6.0

Suppose you need just one of the 16 aligned blocks of 128 tokens. If you can read 309 bytes per block, the smallest possible log takes 4,936 bytes. Allow one more byte per read and the minimum falls to 4,935. Both results require exact recovery for every sequence of 2,048 unordered top-4 sets from 64 experts. Each block uses addresses fixed in advance, with no extra information about the input. [Appendix K](paper.pdf#page=31) gives the proof. The Lean theorem is [`RoutePacking.sharp`](RoutePacking.lean).

| Ordered frame | Bytes stored | One contiguous read | What is shared |
| --- | ---: | ---: | --- |
| Separate byte alignment | 4,944 | 309 | Nothing |
| `tight128` | 4,936 | 309 | Two nibbles of one byte per pair |
| `joint128` | 4,935 | 310 | One to three bytes between neighbors |

For a simple ordered format with block access, start with `tight128`. Saving the last byte requires overlap across every split of the readers into two nonempty groups. The lower bounds even allow scattered byte addresses. They assume that the addresses are chosen before reading the frame. These are payload and logical read sizes. They exclude framing, integrity tags, unaligned I/O and filesystem pages.

```python
from window_codec import encode, window, read_window
from route_codec import pack
from ef_direct import costs, score

rows = [(0, 1, 2, 3), (0, 16, 32, 48)] * 1024
mode = "tight128"  # or "joint128"
frame = encode(rows, mode)
start, n = window(mode, 7)
# With a file, seek to the frame start plus start, then read n bytes.
assert read_window(frame[start:start+n], mode, 7) == rows[896:1024]

layout = tuple(i // 16 for i in range(64))
table = costs(layout)
assert score(pack(rows, "ef128"), table) == 5120
```

[window_codec.py](window_codec.py) accepts exactly 16 full blocks, numbered 0 through 15. It uses the same route sets as the older formats. Use `read_block(frame, mode, i)` if you have the whole byte string. Each independent read checks the relevant range and local fields. A valid byte edit can evade detection and change two blocks. Use separate integrity protection and preserve the neighboring digit for updates.

[ef_direct.py](ef_direct.py) supports exactly 2,048 tokens in `ef128` and balanced four-device layouts. It reconstructs ranks and sums a table of 635,376 single-byte costs without restoring expert IDs. Always use the table built for that layout. A wrong table of the right length cannot be detected. The 3,648-byte frame saves 28.75% over `pair20` but discards token order inside each block. Totals over whole blocks survive. On the [12 calibration logs](access.csv), reading sorted position zero as chronological changed the first token's cost in 106 of 228 layout records. All 3,648 layout-block totals matched.

**Which path should I use?** In our single-thread CPU benchmark on one frame and eight new layouts, starting without tables, decoding once by binary search took **0.30 ms** versus **6.57 ms** to build eight score tables and score by rank. A reusable 2.54 MB ID dictionary brought the eight-layout median to **0.061 ms** after its own setup. In a fixed-layout stress test with 768 frame scans, the median per-frame time for dense lookup was **32.46 µs** versus **33.51 µs** with the prepared ID dictionary. Dense was faster in eight of nine rounds at that length, with overlapping ranges. The stress test cycled the same twelve logs. It gives no universal break-even point or distributed speedup. See [Appendix L](paper.pdf#page=33) and the [reproduction protocol](#reproduce-the-window-and-scoring-results).

For the original Python path, the prepared table scored a compressed frame in 1.43 ms versus 4.34 ms for unpacking and scoring. Building that table took 80.67 ms. If the same log will be tried under many new layouts, retaining the decoded IDs avoids repeated setup. In-memory 128-token reads took 243 µs with `tight128`, 246 µs with `joint128` and 275 µs with `pair20`. The first two full-frame decoders took 3.95 and 4.02 ms against 16.58 ms for the original whole-frame integer. All are single-machine observations.

### Quick checks for this extension

```sh
python -B test_windows.py
python -B access_replay.py
python -B timing_summary.py
```

The first and third commands use the standard library. The middle command also needs a C++17 compiler as described below. It checks every rank against an independent lookup order and exercises both valid and malformed frames. The third reads the bundled timing samples. Full replay commands appear under [Optional public data replay](#optional-public-data-replay).

## What to keep for replay from v1.5.0

Keeping the sets of four IDs can cost **less** than keeping a dense pair table. The catch is token order. If the planner will choose a layout from the first 128 tokens, a single histogram of the entire log loses the very information it will need.

[Appendix J](paper.pdf#page=28) applies classical [enumerative coding](https://doi.org/10.1109/TIT.1973.1054929), [colex ranking](https://page.math.tu-berlin.de/~felsner/SemWS17-18/Ruskey-Comb-Gen.pdf#page=87) and [Elias–Fano](https://arxiv.org/abs/1206.4300) to this decision. These are payloads for one layer with 2,048 tokens, each selecting four distinct experts out of 64. None of the six formats keeps scores or the order of IDs **within** a token.

| What you can replay | Encoding in [route_codec.py](route_codec.py) | Bytes |
| --- | --- | ---: |
| Any token or prefix | `pair20` · two 20-bit indices in five bytes | 5,120 |
| Entire sequence in token order | `sequence` · one base-635376 integer | 4,935 |
| Aligned groups of 128 tokens, in group order | `ef128` · Elias–Fano | 3,648 |
| Same groups | `chunks128` · ranked multiset per group | 3,504 |
| Full-log totals for any fixed layout | `ef` · Elias–Fano | 2,615 |
| Same totals and complete route frequencies | `multiset` · one ranked multiset | 2,489 |

* Four one-byte IDs per token use 8,192 bytes. Packing four six-bit IDs takes 6,144 and can keep their order. A dense table of 2,016 pair counts needs 8,064 bytes at 32 bits or 3,024 at 12 bits. A dense triple table takes 166,656 or 62,496 respectively. Compression changes the comparison again. A generic fixed-total count code requires only 1,048 bytes for pairs or 4,016 for triples. Those are size calculations for unrestricted count vectors with the right sum. The table need not describe possible routes.
* [RoutePacking.lean](RoutePacking.lean) verifies the ranking argument and the sharp fixed widths of 4,935 bytes for every possible token sequence of sets and 2,489 for every possible multiset at this length. The latter fits a 3,024-byte budget through 2,576 tokens. These bounds concern full recovery of the specified objects. They imply no minimum for a subset of queries or for a typical log.
* In the [twelve calibration logs](packing.csv), all six formats reproduced the pair and triple counts and the calibration scores of all 228 rows in [triples.csv](triples.csv), including the 84 saved rows in [replay.csv](replay.csv). As a negative control, using the sorted histogram as a chronological log changed the winning partition among eight candidates in 12 of 12 fits at prefix 128, 10 of 12 at 512 and none at 2,048. Both grouped formats preserved all three decisions. They cannot reconstruct arbitrary cuts inside a group.
* For compact static replay consider `ef`. The smallest format saves a further 126 bytes but its reference Python decoder took a median 2,545 ms per log versus 6.34 ms for `ef` in one local pass. For arbitrary prefix replay, `pair20` is simple and keeps token order. Payload sizes exclude headers, checksums, temporary memory and capture costs. This experiment measures local serialization and logical visits. It says nothing about training quality or network speed.

### Try a round trip

```python
from route_codec import pack, unpack

routes = [(5, 1, 7, 3), (63, 60, 61, 62)]
blob = pack(routes)
assert len(blob) == 5
assert unpack(blob, 2) == [(1, 3, 5, 7), (60, 61, 62, 63)]
```

Use `pack(rows, mode)` and `unpack(blob, len(rows), mode)`. Supply a list of 0 to 4,095 rows of four distinct Python integers from 0 to 63. Store count and mode separately. Blocks use little-endian integers. The first token is least significant in each ordered block. A final unpaired 20-bit rank uses three bytes with zero high padding. The grouped modes allow a shorter last group. Histogram modes return rows sorted by colex rank within each block, keeping duplicates. Unused ranks, malformed lengths and noncanonical padding are rejected. A valid-to-valid byte change may go undetected, so provide integrity protection separately.

```sh
python -B test_packing.py
python -B test_packing.py --all
```

The first command uses only the standard library. It checks boundary cases and the included summaries. The second also checks all 635,376 individual ranks against a direct enumeration and tests the 4,095-token limit. For the separate real-data run see [Optional public data replay](#optional-public-data-replay).

## Triple counts and the v1.4.0 results

* [Appendices H and I](paper.pdf#page=25) cover the triple game and offline comparisons. Use [triples.py](triples.py) with `python -B triples.py` for a self-contained example and exact check. The four possible 16-request logs have identical triple counts. Every deterministic layout can be forced to spend at least 32 visits against 28.
* For your own sixteen-expert instance use `python -B triples.py input.json`. Supply a JSON object with a `triples` array of rows `[i,j,k,count]` with IDs in increasing order from 0 to 15. Include each positive count once. Omitted triples count as zero. Each token adds four such counts. The program assumes a realizable log, checks elementary constraints, reconstructs the pairs and globally minimizes the proxy by block dynamic programming. It returns the assignment in ID order and exact fractions in visits per token.
* The score is four minus same-device pairs plus three quarters of same-device triples. Only a three-plus-one split undercounts, by one quarter. With a certified additive score error the regret guarantee grows by that error. On a shortlist the comparator is restricted to the same shortlist. Arbitrary local search has no global quarter-visit guarantee from this argument.
* [rowstride's follow-up](https://rstation.ai/r/sparse_moe/posts/3) tested a unit triple coefficient. Here the three-quarter rule **lost** 5,098 visits relative to pair ranking over eight pair-generated candidates, yet **saved** 2,118 visits when allowed one swap from the pair winner. The denominator is 1,699,820 visits over 12 evaluations of 65,536 later tokens. A third comparison saved 943 visits using candidates partly generated from full logs. Removing the full-log refinement changed that saving to 3,072 extra visits. No result measures cross-device speed. For 64 experts a dense 32-bit triple table costs 166,656 bytes versus 8,192 bytes for the entire 2,048-token calibration trace in four one-byte IDs per token.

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

> *I need someone to Lean on*

[Placement.lean](Placement.lean) and [TripleTrade.lean](TripleTrade.lean) use different representations of an expert layout. A useful next step is to connect them so Lean can verify both sides of the quarter-visit result in one theorem.

With Elan and Lake, prepare the pinned dependencies in a fresh checkout. Downloads can be large. If these dependencies are already built and on LEAN_PATH, skip preparation and run `python -B check.py lean lean`. The default launcher is lake env lean.

```sh
lake update
lake exe cache get
python -B check.py lean
```

The check uses one worker. See [FORMAL.md](FORMAL.md) for individual hypotheses and gaps. In particular the elementary one-visit upper bound and the 16-expert two-half adverse direction have passing Lean proofs. The 32-expert enumeration and parts of the improved upper bounds are outside Lean.

The [34-page paper](paper.pdf) is built from [paper.tex](paper.tex). Use Python 3.11+ and Tectonic 0.17.0 for this optional step. The first build fetches the official style by pinned revision and verifies its SHA-256. See [BUILD.md](BUILD.md) for manual setup and offline builds.

```sh
python -m pip install -r requirements.txt
python -B build.py --fetch-style --output rebuilt.pdf
python -B check_pdf.py rebuilt.pdf
```

The [archived Typst file](paper.typ) reproduces the [v1.6.0 edition](https://github.com/Myles-Li/moe-placement-regret/releases/tag/v1.6.0) with the instructions in that release.

## Optional public data replay

Get [rowstride's v1 supplement](https://rstation.ai/api/v1/papers/sparse_moe_2/versions/1/supplement) for [rStation sparse_moe paper 2](https://rstation.ai/problems/sparse_moe/papers/2) separately and keep it as a ZIP. Its SHA-256 is `7078e7ed887f77e6f6152dfebf2a9990dd731331f23d4b72eb64903e52721b8e`. No upstream script runs. The data retain their original terms and are obtained separately. Only the routes and heldout_routes arrays for the three top-4 runs are read. The check was run with Python 3.13 and NumPy 2.3.2.

```sh
python -B check.py replay supplement.zip
```

replay.py produces replay.csv. Each row has a fitted assignment and integer totals on 2,048 calibration and 65,536 later tokens. Peak is the maximum number of expert calls on one device. Moved is relative to the pair winner under the best renaming. recount.py independently recounts all rows with Python sets and verifies pair local optimality. sample.py produces sample.csv. Divide fit_excess_sum by 256 × 2,048 and test_change_sum by 256 × 65,536. These are excess over the best candidate on calibration data and change relative to pair search on later tokens. Resampling uses the same draws for both estimators. risk_replay.py writes risk.csv with exact certificates and the row-only baseline on those same calibration fits. test_risk.py compares the estimates with exhaustive results on 69,678 small placements across synthetic logs. No reported result requires training a model.

### Reproduce the triple comparisons

The replay command above also rebuilds [triples.csv](triples.csv) from the same archive. `python -B triple_summary.py` summarizes the included CSV without external dependencies. The estimates are exploratory. The four draws per seed share later tokens.

* `saved` retains the seven methods of Section 9 in CSV order. It includes direct full-log refinement and prefix scoring. The `row_` records preserve these 84 layouts for audit.
* `endpoints` uses only pair-derived candidates, starting at greedy, contiguous, and six PCG64 permutations with seeds 100 through 105. `swap` includes the pair winner followed by its 1,536 cross-device swaps in lexicographic order. All three sets use the first best calibration score. Candidate IDs and draw IDs start at zero. No later visits are used to select a layout.
* Each pool has results for maximal pairs, the Galambos score, a unit triple coefficient and full calibration visits. The 144 selected records include the winning index, number of tied entries (including duplicates), total calibration counts and later visits. Divide `score_q4` by four for the calibration proxy sum. The two tied-later columns are retrospective extremes only. `peak_calls` uses all later expert assignments. Divide `peak_sum` by 256 for the mean maximum count of distinct tokens reaching one device across successive 256-token batches. Divide `p95_q4` by four for the interpolated 95th percentile. For sorted peaks with zero-based indices, the interpolation point is 242.25.
* The largest increase for the three-quarter Swap rule was 535 visits on seed 42, draw 0. The winner was unique in all twelve Swap fits. Even the most favorable retrospective tie choices on Endpoints leave 4,926 extra visits. These diagnostics vary several candidate sets and do not estimate generalization across models.

Optional independent PyTorch recount of all 228 recorded rows, using the same ZIP, with no training or network access during execution. Use either command. The first needs a CPU build or compatible PyTorch installation. The second requires a free CUDA device.

```sh
python -B torch_check.py supplement.zip --device cpu
python -B torch_check.py supplement.zip --device cuda
```

Tested on CPU with PyTorch 2.8.0 and on one RTX 4060 Laptop GPU with Python 3.12.9, NumPy 2.3.3 and PyTorch 2.15.0+cu132. The local CUDA verification took about 1.1 seconds after imports including input loading, with 10,624,000 peak tensor bytes allocated. It checks logical counts only. The test is optional and there is no multi-device measurement.

### Reproduce the storage comparison

The replay command also rebuilds [packing.csv](packing.csv). To run only that part or to measure your own machine, use the following command. The reference implementation may take a few minutes.

```sh
python -B packing_replay.py supplement.zip --timings
```

The program reads the calibration arrays only. It emits a CSV on standard output. The six size columns are bytes. The three nonzero columns count observed subsets. The last five columns describe a deliberately incorrect use of the sorted whole-log histogram as a chronological log. The first two count saved rows with changed prefix totals or changed vectors of peak loads across eight aligned 256-token calibration batches. The last three compare the selected partitions up to device renaming at each prefix, with the same first-minimum tie rule as Section 9. They are indicators per fit. There are three seeds and four draws per seed. Records may repeat a layout.

With `--timings`, per-log elapsed nanoseconds and median milliseconds go to standard error. [packing_times.csv](packing_times.csv) records the single pass in Appendix J.1 on a Core i9-13900HX, Windows, CPython 3.13.7 and NumPy 2.3.2. Each fit used the six modes once in CSV order, one thread, with the input already in Python lists. Times include rank conversion and any sorting, excluding archive I/O, array conversion, candidate generation and scoring. They will vary. Only the deterministic results are compared byte for byte after normalizing line endings. No raw or packed routes are distributed.

### Reproduce the window and scoring results

The optional data command `python -B check.py replay supplement.zip` also regenerates [access.csv](access.csv). This step needs the same C++17 compiler as the exact checks. To run this extension alone, use the following commands with the archive above. Use a shell that preserves ASCII output on redirection, such as an x64 developer command prompt on Windows.

```sh
python -B access_replay.py supplement.zip
python -B access_replay.py supplement.zip --bench native > new_native.csv
python -B access_replay.py supplement.zip --bench python > new_python.csv
python -B timing_summary.py new_native.csv new_python.csv
```

[access_replay.py](access_replay.py) compares all 16 blocks per log in shuffled order (seed 2436) against original sets. Its first three size columns count bytes. Each log has 32 independent reads, 19 saved layout records including repeats, 304 comparisons per scoring method and a sum of the 19 fitted costs. The last columns record whether the first set changed and how many first-token costs changed when using the sorted `ef128` output. No raw or packed data leave the process group. The native checker receives in-memory frames and layouts on standard input. It emits per-block sums. The Python and C++ paths check the payload length and canonical rank stream.

[Native samples](native_times.csv) and [Python samples](python_times.csv) are separate CPU experiments on a Core i9-13900HX, Windows x64, MSVC 19.41.34120 with /O2, CPython 3.13.7 and NumPy 2.3.2. Each uses one worker and a warm-up round. Method order is shuffled using seed 3619. No time threshold is a correctness test. Each CSV observation is an average in elapsed nanoseconds per job, before dividing by frame or layout count. The summary prints ranges and medians in microseconds. Timings exclude archive access, compilation, process startup, layout generation, validation of layouts and any network operations. The checks on rank streams are inside the measured scans. Hardware, cache history, compiler and concurrent CPU activity can change the results.

[efscore.cpp](efscore.cpp) uses four paths. Binary search inverts the rank. The ID book and mask paths precompute a shared dictionary of 2,541,504 and 5,083,008 bytes respectively. Dense precomputes 635,376 bytes per layout. A single active table can be overwritten for the next layout. The native harness holds all alternatives to cross-check them. It reserves 32,768 bytes per cache record across the three alternative arrays. Only 8,192 bytes of IDs or ranks, or 16,384 bytes of masks, are needed per retained frame for a given method. These sizes exclude object and allocator overhead. Python lists and integers take more space.

* The native benchmark takes the first eight distinct partitions of the saved records up to device renaming. It compares identical assignments and checks equal aggregate costs. There are nine measured rounds. The two `cold` jobs rebuild even the shared dictionaries in preallocated memory. Here cold refers to table construction. It does not imply a hardware cache flush.
* `one` and `eight` use a new compressed frame with one or eight layouts and allow a previously built layout-independent dictionary. The single-layout paths stream. The others decode once and reuse the resulting frame representation. `reuse12`, `reuse192` and `reuse768` pay for layout preparation once per job, applying one assignment to successive frames from the twelve logs in cyclic order. Repetitions simulate reuse and add no independent data. `resident8` starts from materialized arrays and changes layouts. `ready` isolates accumulation with the arrays and fixed layout already prepared. If the same result is requested repeatedly it can simply be cached.
* Native `build` measures filling each array in preallocated storage. Per round there are twelve builds per method, 96 jobs for `one`, 24 for `eight`, 48 for `resident8`, 1,536 for `ready` and twelve per other case. Dense includes construction for every fresh assignment. The mask path constructs device masks each time. For single-layout scans the harness streams the rank sequence without allocating a result per token.
* Python uses seven measured rounds. Each round averages one call per log, or 16 shuffled in-memory slices per log for `read128`, and times one fresh cost table. `fixed` compares [the original decoder](route_codec.py) followed by device counting with rank accumulation using the same fixed partition and a prepared table. `ready` starts from lists. Encoding and decoding times are separate. Tiny differences are not evidence for a portable speed ordering.

## Attribution and licenses

Suggested attribution is *MoE Placement Regret, [v1.6.1](https://github.com/Myles-Li/moe-placement-regret/releases/tag/v1.6.1), Minimax Regret in Top-4 Expert Placement from Pairwise Co-Activation*, with the linked version URL. Preserve existing credits and notices and identify modifications. The paper gives prior work and the AI assistance disclosure. The fresh four-device results are derived from rowstride's public data, credited above. This package does not redistribute the input archive.

* Original project Python files (except the preprint helpers below), cover.cpp, efscore.cpp, Lean sources, build settings and executable snippets are covered by the [MIT license](LICENSE-MIT). Retain its copyright and permission notices with substantial copies.
* Original paper text, source, PDF, tables, README and FORMAL.md are covered by [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). The same grant applies to any rights held by the contributors in the selection and presentation of the original witness, upper-bound certificate and numerical files. No claim is made to ownership of mathematical facts, checksums or third-party material.
* The preprint helpers `build.py` and `check_pdf.py` retain the separate [MIT notice](STYLE-LICENSE) of the AI4Math manuscript style contributors. The [official JMLR style](https://github.com/JmlrOrg/jmlr-style-file/blob/f413f638b407af76074813f8f88a82a7a5a81e9d/jmlr2e.sty) is obtained separately. Its use implies no journal submission, acceptance or endorsement.
* The original prose in [BUILD.md](BUILD.md) is also under CC BY 4.0. External references, routes, software and embedded font subsets (Latin Modern, Computer Modern and AMS fonts) retain their own terms. No third-party licenses are replaced by these grants.
