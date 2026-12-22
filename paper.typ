#set document(title: "Minimax Regret in Top-4 Expert Placement from Pairwise Co-Activation",date:none)
#set page(paper:"a4",margin:(x:24mm,top:23mm,bottom:23mm),
 header:context if counter(page).get().first()>1 [#text(size:8.5pt,fill:rgb("#23615c"))[EXPERT PLACEMENT #h(1fr) PAIRWISE CO-ACTIVATION] #v(-3pt)#line(length:100%,stroke:0.45pt+rgb("#86aba5"))],
 footer:context [#text(size:9pt,fill:rgb("#45615e"))[Research note #h(1fr) #counter(page).display("1")]])
#set text(font:"Libertinus Serif",size:12pt,lang:"en")
#set par(justify:true,leading:0.69em,spacing:0.78em)
#set heading(numbering:"1.")
#show heading.where(level:1): it => {set text(size:17pt,fill:rgb("#104d4b")); it}
#show heading.where(level:2): it => {set text(size:13pt,fill:rgb("#104d4b")); it}
#show raw: set text(size:9pt)
#let note(body)=block(fill:rgb("#eef6f4"),inset:10pt,width:100%,stroke:(left:2pt+rgb("#19716a")),body)
#let grid(columns,..cells)={
 set text(size:10.7pt)
 table(columns:columns,align:(x,y)=>if x==0 {left} else {center},inset:5pt,stroke:none,
 fill:(x,y)=>if y==0 {rgb("#dcece9")} else if calc.odd(y) {rgb("#f4f8f8")},..cells)
}
#text(size:23pt,weight:"bold",fill:rgb("#103d40"))[Minimax Regret in Top-4 Expert Placement from Pairwise Co-Activation]
#v(7pt)
*Abstract.* A dispatcher can send one copy of a token to each device that holds a selected expert. Suppose a planner keeps exact counts of every pair of experts selected together but discards the four-expert lists. How much can any deterministic planner lose, even with unlimited computation? With four devices of equal capacity and no replication, we bound the worst additive loss against a full-information optimum between $19/24$ and $1-10^(-6)$ destinations per token. The lower bound uses one table on 32 experts and an exact finite covering certificate. On 16 experts a weighted table has value exactly $264/365$, and an explicit rule guarantees $9/10$ on every table. Its worst case is attained on a table of value $3/5$. Our lower-bound tables have equal expert loads. On the 32-expert table and a simpler 16-expert table of value $2/3$, every maximizer of within-device pair weight can lose a full destination, and a different deterministic rule does better. We also solve the randomized games on these two tables. With labelled triple counts, minimizing a different score guarantees a loss of at most $1/4$. On a separate sixteen-expert example each layout can incur at least 32 visits against 28 over sixteen requests. We combine a classical union bound with a four-device extension of an existing parity example. A four-device replay on public pretraining routes finds small, mixed changes on held-out tokens. The construction measures information loss and gives no timing guarantee.

= The placement decision
If four experts are spread across four devices, each selected token touches four destinations. If two experts share a device, a single send can serve both. A planner may therefore try to put frequently paired experts together. The difficulty is that the six pairs in a group of four can save at most three visits.

A simple example uses the 20 lines of the affine plane of order four. Each of its 16 points occurs five times and each pair occurs once. Placing the points by parallel lines gives 68 visits. A partition into four arcs gives 56. Any proposed balanced partition can be made the first one by renaming points without changing the pair table. Section 3 derives both costs. The harder question is whether one should expect the most symmetric table to be the hardest.

#note[*Main finding.* Nonuniform pair counts can be more damaging. For one table on 32 experts, every fixed placement has a compatible routing law under which it costs at least $67/24$ visits and the best placement costs exactly $2$. The law may depend on the placement. No single law could defeat all placements.]

This changes the choice facing a team with a hard tolerance. A pair-only deterministic planner cannot promise a gap of three quarters of a visit for all workloads. Teams with a typical-case goal should measure how often the missing information changes a decision. In our replay, even ranking candidates on the complete calibration log sometimes hurt on later tokens. Appendix H asks how much the worst case improves with triples. Appendix I tests candidate sets. Appendices J–L compare storage, independent reads and the cost of replay.

#pagebreak()
= Model and guarantees
Let $E$ be a labelled set of $4b$ experts for integer $b>=1$. A layout assigns each expert to one of four devices, exactly $b$ to each. Write $cal(L)$ for these assignments. A route $S$ is an unordered four-subset drawn from an arbitrary law $P$, unchanged by placement. A finite log induces its empirical law. Device labels have no cost, and local service counts. With $n_j$ selected experts on device $j$, define
$ v_L(S)=sum_j bold(1) [n_j > 0], quad c_L(S)=sum_j binom(n_j,2), quad V(P,L)=bb(E)_P v_L. $
The observation is $M_(i j)=Pr_P(i,j in S)$ for distinct experts. The row sum divided by three gives the individual activation rate. The expected collision count $C_L=bb(E)_P c_L$ equals the sum of $M_(i j)$ over unordered co-located pairs. Write $C^star = max_L C_L$ and $O(P)=min_B V(P,B)$. All layout extrema use $cal(L)$.

For a realizable $M$ let $cal(P)(M)$ be its set of laws. Define
$ r(M)=min_L max_(P in cal(P)(M)) (V(P,L)-O(P)), quad R_b=sup_M r(M), quad R=sup_b R_b. $
A choice for each table defines a deterministic rule. No log order, seeds correlated with the routes, or later changes to the placement are available. For $r_"mix"(M)$ replace the outer minimum by a minimum over distributions on layouts and average $V$ over an independent draw after the adversary has fixed $P$.

#note[*Theorem 1.* $19/24 <= R <= 1-10^(-6)$ and $264/365 <= R_4 <= 9/10$. Appendices D and E prove the 16-expert bounds. Two other examples illustrate the effect of randomization. The pair column gives the worst loss of every layout maximizing $C_L$ on that table.]
#grid((1fr,1fr,1.35fr,1fr,1fr),[Table],[Capacity],[Deterministic],[Mixed],[Pair],
[Two halves],[4],[$2/3$],[$1/2$],[1],
[Four pools],[8],[$[19/24,8/9]$],[$29/64$],[1])
The lower endpoints are finite guarantees. The exact values of $R$ and $R_4$ and finite attainment of $R$ are open. At fixed $b$, the supremum is attained. Introduce one law $P_L$ per output and a common table, impose the marginal equalities, and maximize $min_L (V(P_L,L)-O(P_L))$ over this compact set. The objective is continuous and each law can be chosen separately at fixed table.

*Exact decision procedure.* For each ordered pair $L,B$, maximize $sum_S p_S (v_L(S)-v_B(S))$ over nonnegative weights with the given pair sums. These automatically sum to one. Take the maximum over $B$, then the minimum over $L$. This finite procedure is expensive. For a fixed pair, any signed pair prices whose sum on every route dominates the cost difference give an upper certificate by taking expectations.

#pagebreak()
= What a pair score guarantees
#grid((1.5fr,1fr,1fr,1fr,1fr),[Occupancy],[$v$],[$c$],[$2v+c$],[$v+c-4$],
[4],[1],[6],[8],[3],[3 + 1],[2],[3],[7],[1],[2 + 2],[2],[2],[6],[0],
[2 + 1 + 1],[3],[1],[7],[0],[1 + 1 + 1 + 1],[4],[0],[8],[0])
The last column counts redundant pairs, as in rowstride [4]. A device with $n$ hits contributes $binom(n,3)-binom(n,4)$ to it. The table gives
$ max(4-C_L, 3-C_L/2, (10-C_L)/4) <= V(P,L) <= 4-C_L/2. $
Every layout with $C_L=C^star$ thus has loss at most $min(C^star/2,1,(6-C^star)/4)$. If a solver certifies $C^star - C_L <= delta$, the same comparison gives at most $1+delta/2$. For $b<=2$ the exact cost is $4-C_L$, so the minimax loss is zero. At $b=3$ no quadruple fits on one device. Then $v<=4-2c/3$, so maximizing the pair score gives loss at most $min(C^star/3,1-C^star/6)<=2/3$. Another useful upper bound pairs the four devices into two halves. Each half costs at most one plus the product of its two occupancies. Hence
$ V(P,L)<=2+W_(1 2)+W_(3 4), $
where $W_(i j)$ is the sum of pair weights between devices. Any matching may be used.

== Uniform tables and relabelling
If all entries coincide, $C_L=6(b-1)/(4b-1)$ for every layout. Its regret is at most $3(b-1)/(4b-1)<3/4$. On the affine plane take lines $x=t$ and $y=a x+t$ over $bb(F)_4$. The vertical partition gives four single-device routes and sixteen four-device routes. The values $y+x^2$ give four balanced classes. A nonzero slope gives a two-to-one map since $x^2+a x$ is additive with kernel $\{0,a\}$, while slope zero and vertical lines hit all four values. The costs attain both bounds.

For $b=4m$, put $m$ experts in each cell of a four-by-four grid. Rows have occupancy type 4 or 1111 and columns have type 22 or 1111. In lexicographic order of these two lists give the four combinations weights
$ 3(m-1), quad m+2, quad 9m, quad 3m $
out of $16m-1$. Select uniformly within each positive-weight class. The pair counts by same cell, row only, column only and neither are proportional to $m-1,3m,3m,9m$ by counting the six pairs. Symmetry within each category makes the table uniform. Rows attain the upper cost, columns the lower. A permutation can align rows with any fixed output because all blocks have equal size. The table stays fixed. This proves equality for these capacities and a uniform-table supremum of $3/4$, never attained at finite size.

#pagebreak()
= Two halves and sixteen experts
Use two halves $h=0,1$. Each contains a two-by-two array of cells with two experts per cell. In units of $1/24$, a pair has weight 1 across halves, 0 across diagonally opposite cells in one half, and 2 otherwise. Each expert occurs with probability $1/4$. A device can carry at most 12 units of internal weight, attained only by a full row or column. Indeed a clique of positive edges within a half uses at most two adjacent cells. Thus $C^star=2$ and $O(P)>=2$. Any optimizer of the pair score chooses one of the two directions independently in each half.

*Four compatible logs.* Independently transpose the arrays or leave them unchanged. In these coordinates write an expert as $(h,i,j,k)$ with row, column and within-cell bit. Include each full row twice. For each bit quadruple $(j,l,s,t)$ include the route
$ (0,0,j,s), quad (0,1,j,s ⊕ l), quad (1,0,l,t), quad (1,1,l,t ⊕ j), $
where $⊕$ is exclusive or. There are 24 tokens. Each cross-half pair occurs once because its columns determine $j,l$ and its endpoint bits determine $s,t$. Each pair in a row occurs twice. Each pair spanning rows in one column occurs twice because its bit difference determines the other column. These cases exhaust all positive entries. Placing by columns gives exactly 48 visits. Placing by rows gives 72. The direction can be chosen to make any pair maximizer the rows.

*Why every output loses at least 16 visits.* For each half containing a full axis block of the proposed layout, make that block a row. Two disjoint axis blocks in the same half are parallel. Other halves may be oriented freely. Every device now receives at least 16 visits. To see this, let $w$ be its internal pair weight in integer units. Its cost is at least $24-w$ by the last column on page 3. The only cases needing more care have $w>8$.

- A two-and-two split between halves has $w<=8$. A three-and-one split exceeds 8 only for a triple in a row or column. A row triple occurs together twice. A column triple contains a full cell and one other expert. When that other expert co-occurs with the fourth, cross-half expert, the full cell supplies a third hit. Either way at least one redundant pair covers the deficit of one.
- Four experts in one half have $w=12-2d$ with $d$ forbidden pairs. For $d=0$ this is a row with 18 visits. For $d=1$ the cell counts are $2,1,1,0$, with the two singletons opposite. The row through the double cell supplies a triple twice.

For the reverse bound, within each half use the bit $k$ to split its eight experts into two devices. No compatible route has three experts on such a device, since any three distinct cells contain opposite cells. This gives $C_L=4/3$ and $V=8/3$ for every law. Hence the table value is exactly $2/3$.

#pagebreak()
= Four pools and thirty-two experts
Write each expert as $(i,a,s)$ with pool $i in {0,1,2,3}$, index $a in {0,1,2,3}$ and bit $s$. The two experts with the same pool and index are twins. In units of $1/72$ set the pair weights as follows.
#grid((2.3fr,1fr,1fr),[Pair category],[Number],[Weight],[Twins],[16],[3],[Other pair in one pool],[96],[0],[Different pools],[384],[1])
Every expert has frequency $1/8$. If $n_(i j)$ counts experts from pool $i$ on device $j$, its device's cross-pool pair count is $(64-sum_i n_(i j)^2)/2<=24$. Thus $72 C_L<=3 dot 16+4 dot 24=144$. Equality requires keeping every twin together and assigning exactly one twin from each pool to each device. These conditions suffice, so $O(P)>=2$.

== A family of integral adversaries
Independently number the twins within each pool. Identify indices with two-bit words and use bitwise exclusive or $⊕$. Choose either parity class of permutations of four indices. Construct a 144-token log.

+ For every unordered pair of pools and every common index, take the two complete twins at this index twice. This gives 48 tokens.
+ For each of the twelve permutations $pi$ in the class, take one expert of index $pi(i)$ in each pool $i$. Use all eight endpoint vectors with a prescribed parity on a subset of three or four positions. Both subset and parity can be chosen separately for each $pi$.

Each twin occurs six times as a pair. A cross-pool pair with equal indices occurs twice in the first part. For unequal indices there is exactly one completing permutation of the prescribed parity, since the two remaining images can be exchanged. Exactly two bit vectors give the requested endpoints. This proves compatibility for every choice.

Choose a permutation $sigma$ of the opposite parity and put twin $(i,a)$ on device $a ⊕ sigma(i)$. The first part always hits two devices. In the second, $pi ∘ sigma^(-1)$ is odd. On four points it is a transposition or a four-cycle. For a transposition the differences with the identity are two zeros and two equal nonzeros. Along a four-cycle, opposite edges have equal differences since the four words sum to zero under exclusive or. Adjacent differences are distinct. Hence all routes have type 22 and the oracle costs 2.

Every pair maximizer can be numbered to assign each twin to its index. It then sees one device on the first part and four on the second, averaging 3. This proves sharpness of the pair rule even when ties can be resolved with the entire table.

#pagebreak()
= The finite covering certificate
A deterministic planner may sacrifice collisions. We have to attack those outputs too. We describe the finite calculation precisely so that both coverage and feasibility can be checked without an optimizer.

*Proposition 2.* For every balanced assignment of the 32 experts there is a law with the table of Section 5, a two-visit comparator and mean cost at least $67/24$ on the assignment.

*Reduction.* Encode devices as four colors. Order the two colors on a twin, then sort the four twins in each pool. This gives $binom(10+4-1,4)=715$ possible pool descriptions. Each has a histogram with four entries summing to eight. Take four histograms in sorted order whose column sums are eight, determining the last from the first three. Keep only the lexicographically least sorted histogram matrix under simultaneous color permutations. For each histogram choose any corresponding pool description, sorting descriptions within equal histograms. These operations preserve both the table and the costs under transport. Every assignment has a representative. Residual symmetries may give duplicates.

*First pass.* For each retained description, try the Section 5 logs. Fix the first pool numbering and vary the other three over all permutations. For each parity class sum the costs of the double-twin routes, then, independently for each permutation in that class, the largest of ten eight-route costs. An integer total of 402 suffices since $402/144=67/24$. Fixing a numbering cannot invalidate a witness. Failure here simply sends a description to the second pass.

*Second pass.* Identify the remaining descriptions under all color permutations and re-sorting. For each resulting class the compressed file supplies a layout and positive integer route weights. A row in this file stands for its average over independent swaps of the endpoints of each twin having equal output colors. Such swaps preserve the claimed cost and the comparator $B(i,a,s)=a$. Each route touches exactly two comparator devices. The verifier counts endpoint pairs over their orbits with denominator at most four, checks all 496 marginals and compares the cost to $67/24$ by integer multiplication. Linear programs suggested the witnesses. Their stopping tolerances play no role in verification.

#grid((2.7fr,1.3fr),[Check],[Count],
[Labelled assignments recovered with multiplicities],[99,561,092,450,391,000],
[Descriptions tested],[1,617,398],
[Sent to the second pass],[4,635],
[Classes with checked rational witnesses],[3,118])
The first count equals $32!/(8!)^4$. For this check expand the histogram orbit, pool order, twin orders and endpoint orders with their exact multiplicities. Every remaining class is removed exactly once by a witness. This proves Proposition 2 by finite exhaustion. The verifier consists of _cover.cpp_ and _verify.py_. Only the latter reads the exceptional witnesses.

#pagebreak()
= A robust alternative and randomization
For the 32-expert table, combine pools 0 and 1 in one half and pools 2 and 3 in the other. In each half place two intact twins per pool on each of two devices. The between-device pair weight in each half is $(4 dot 4 + 4 dot 4)/72=4/9$. The matching bound gives $V<=2+8/9$. The planner can read off pools and twins from the zero and heavy edges. This proves the deterministic upper endpoint for that table. Appendix C proves the uniform strict upper bound. Appendices D and E complete Theorem 1.

*Ties and loads.* Mix every adverse law for a given table with the same auxiliary law of mass $epsilon>0$. Give positive mass to every four-subset inside a block of one specified pair maximizer and no mass elsewhere. The unique new pair maximizer up to device names is this specified layout, because its blocks are connected by positive auxiliary edges internally. Its worst loss is at least $1-4epsilon$ by comparison with its former adversarial comparator. The deterministic lower bounds $r_0$ persist as $(1-epsilon) r_0 - 3 epsilon$ using the appropriate old comparator for each output. Uniform auxiliary weights preserve equal loads. Unequal block masses give unequal frequencies. Exact uniqueness cannot attain a loss of one for the maximizing rule, since equality requires a different maximizer. Its supremum is one.

*A general mixed bound.* A uniform balanced layout costs $u_b=4(1-binom(3b,4)/binom(4b,4))$ in expectation for every route. Choose between this lottery and a pair maximizer using the two loss bounds $u_b-(10-C^star)/4$ and $(6-C^star)/4$. Their minimum is at most their average $(u_b-1)/2$. The miss probability increases with $b$ by its four-factor product formula. Thus for all $b>=4$ the mixed loss is at most $87/91$, using $u_4=265/91$. The deterministic bounds on page 3 cover smaller sizes.

== The 16-expert mixed game
Choose the row or column direction by a fair coin in each half independently. Let $a,b$ be the probabilities of a route contained in one half or split three to one. Counting within-half pairs gives $4a+b=4/3$. A contained route must fill adjacent cells. A triple must also lie on an axis. Averaging the redundant pairs yields mean cost $2+3a/2+b/2$. If an optimal layout is axial its cost is at least $2+b/2$ by the local bound on $2v+c$ for three-to-one splits. Otherwise at least two device blocks are nonaxial. Each loses at least two integer pair units from 12. The oracle then costs at least $2+1/6$. Both cases give regret at most $1/2$. Conversely, choose uniformly among the four logs in Section 4. Any fixed device receives at least 16 visits on average unless it is axial, when it averages 15. Thus the mean cost is at least $60/24$ against 2. Averaging over the planner's draw proves equality.

== The 32-expert mixed game
Choose an independent uniform bijection from each pool's twins to the four devices. The only possible pool occupancy types are 22, 211 and 1111. They yield two, three or four independent uniform destinations before deduplication, with means $7/4,37/16,175/64$. Their respective twin counts are $2,1,0$, with overall mean $2/3$. The largest mean cost over these mixtures is $157/64$, obtained at probabilities $0,2/3,1/3$. This gives loss at most $29/64$.
#pagebreak()
= Why the mixed bound is tight
Choose the same random bijections, now for a hidden comparator. With probability $2/3$ use type 211 and otherwise type 1111. Given the type, draw uniformly from routes that have comparator occupancy 22. Both sets are nonempty. For each fixed comparator the symmetry group permutes pools, device names and twin endpoints. It acts transitively on twins and separately on cross-pool pairs with equal and with distinct comparator devices. Expected twin count is $2/3$. Of the remaining $16/3$ pairs in expectation, $2-2/3=4/3$ share a comparator device, exactly the fraction $1/4$ among cross-pool pairs. This proves the prescribed table for each hidden comparator. Each law has optimum 2.

After averaging over comparators, routes are uniform within each pool type by independent permutations of twins. For any fixed output device write $u_i=1-n_i/8$, where $n_i$ of its experts belong to pool $i$. A single draw in pool $i$ misses with probability $u_i$, a whole twin misses with probability at most $u_i$, and draws in distinct used pools are independent conditional on the occupancy pattern. As $sum_i u_i=3$, the miss probability is at most
$ 2/3 dot (sum_(i<j<k) u_i u_j u_k)/4 + 1/3 product_i u_i <= 2/3 (3/4)^3+1/3 (3/4)^4 = 99/256. $
The inequality follows by averaging pairs of variables at fixed sum, or by Maclaurin's inequalities. The expected cost across four devices is at least $157/64$. This holds after averaging over any planner's independent random choice, so some fixed law witnesses the lower bound. Together with Section 7 this proves $r_"mix"=29/64$.

== Adding a sample to the table
For a pool of $K$ layouts fixed using only $M$, use $m$ independent full routes from the same law to estimate $V(P,L)$ by
$ hat(V)_L=1/m sum_(t=1)^m (v_L(S_t)+c_L(S_t)/2)-C_L/2. $
The correction has mean zero. By Section 3 the sampled summand is between 3 and 4. Hoeffding's inequality [12] and a union bound give simultaneous error at most $sqrt(ln(2K/eta)/(2m))$ with probability at least $1-eta$. Minimizing the estimate loses at most twice this quantity against the best candidate. The direct visit bound is three times as large. This is a range guarantee, with no uniform variance or downstream performance claim. For an empirical table, resampling the log with replacement implements the premise. New traffic can drift. Selecting layouts on the same sample requires controlling the larger search space.

Storing 16-bit route masks for 16 experts uses 40 bytes for the 20-token example, compared with 480 bytes for 120 dense 32-bit pair counters. A dense four-set histogram takes 7,280 bytes. With 64 experts, four byte-sized IDs per token use 8,192 bytes for 2,048 tokens versus 8,064 bytes for the pair table. These raw sizes exclude indexing, compression and metadata. Counting pairs also requires six updates per token.

#pagebreak()
= A four-device replay on public routes
We use the last-layer expert IDs in the public supplement to rowstride [4]. Each of three top-4 runs has four calibration draws of 2,048 routes and a common later set of 65,536 tokens from 32 packed rows. We fit new four-device layouts with 16 of 64 experts per device. The original study used eight devices and a workload ceiling. Our experiment imposes only equal slot counts. It measures logical visits. We use neither model weights nor the original study's fitted mappings.

Greedy fills devices in order, seeding by largest degree and then adding the expert of largest total raw affinity to the open group. Pair search takes the steepest strictly improving pair swap from eight starts (greedy, contiguous and six seeded random assignments) and chooses the largest final pair score. Replay selects among the same eight endpoints by visits on the indicated calibration prefix. Refinement starts at the pair winner and allows any strictly visit-improving best swap on all 2,048 routes. Ties use the first candidate in the code's order.

#grid((1.5fr,1fr,1fr,1fr,1fr),[Method],[Fit visits],[Later visits],[Peak / mean],[Moved],
[Contiguous],[2.77478],[2.77737],[1.0880],[40.92],
[Greedy],[2.19629],[2.22834],[1.1729],[21.25],
[Pair search],[2.13497],[2.16143],[1.1510],[0],
[Replay 128],[2.14726],[2.18036],[1.1353],[17.75],
[Replay 512],[2.14168],[2.17522],[1.1355],[15.67],
[Replay 2,048],[2.13375],[2.16615],[1.1549],[5.25],
[Refinement],[2.13094],[2.15925],[1.1503],[2.42])
All entries average the 12 fits. Fit visits use the entire calibration log. Peak counts later expert calls on the busiest device relative to equal load. Moved counts experts differing from the pair winner after an optimal renaming. No arm is a certified global optimizer. Search effort varies between methods.

On later data, replaying all 2,048 routes within the candidate pool tied in eight comparisons and lost in four. Refinement saved 1,713 visits out of 1,699,820 pair-search visits across the repeated evaluations. Six fits improved, four tied and two worsened. The largest deterioration was 515 extra visits on run 44, draw 2. Reusing later tokens across draws precludes interpreting these as independent replications.

*Separate resampling diagnostic.* In each fit, we draw 256 paired resamples with replacement. At sizes 128 and 512, mean excess calibration visits over the best of the eight endpoints fell from 0.01511 to 0.00706 and from 0.00720 to 0.00277 with the correction of Section 8. The corrected choices still cost 0.00971 and 0.00541 more later visits than pair search. This diagnostic was added after inspecting the prefix comparison.

#pagebreak()
= Relation to earlier work and scope
CAP [1] uses a co-activation graph, with intersection divided by union, to place experts. PlaceMoE [2] uses source-conditioned demands and pair counts to generate candidates, then evaluates complete routes. Expert Coupling [5] also uses balanced pair swaps. MoEAtlas [3] gives same-table counterexamples, including a parity shift with eight experts on two nodes. In its Table 19, ranking reversals coexist with identical winners on three candidate pools. Rowstride [4] derives the redundant-pair identity and measures swap disagreements. We use this prior work to motivate the decision problem. The additional step is a common table with a quantitative loss certificate for *every* output of *any* deterministic planner, together with distinct mixed values. Candidate ranking errors alone leave open a third layout that works well in every case.

Hypergraph connectivity minus one counts visits beyond the first. Computational hardness for known hypergraphs [6] and random graph-projection recovery [7] address different inputs or goals. Database partitioning [8] also represents transactions by hyperedges. Classical union bounds [9,10] can estimate coverage of one group from intersections. Our lower bounds require compatible simultaneous routes and a feasible global comparator. The finite geometry, moment bounds, symmetry reduction, concentration and linear programming principles used here are standard tools.

*Scope.* The distinction matters when the implementation actually coalesces sends. With a uniform independent source among the devices, expected remote destinations equal $3V/4$. A correlated source needs separate measurement. A dispatcher that sends once per expert has four assignments regardless of layout. To value a move, measure remote bytes and link contention, peak compute, dispatch and combine overlap, logging overhead and the cost of moving weights over the expected lifetime of the layout. None of our counts measure latency, throughput or answer quality. The DBRX architecture [11] motivates the size 16, but the 20 lines and all adversarial laws here are synthetic.

*Open questions.* The exact $R$ and $R_4$ remain open. Appendix F treats uneven capacities and Appendix G tests fixed layouts. The known general lower bound already exceeds the supremum for constant pair tables. The strict upper bound in Appendix C rules out even a sequence of tables approaching a loss of one for optimal decisions. The improvement is quantitative but very small. On the four-pool table the deterministic interval still has width $7/72$. A short proof replacing the exhaustive certificate would help identify which configurations govern the gap.

*Verification and disclosure.* The companion files include exact finite checks and partial Lean proofs. Lean verifies the one-visit bound, the two-half 16-expert lower bound, the triple-score guarantee and the parity obstruction in separate representations. The coverings in Section 6 and Appendices D–E and the finite upper certificates use exact code outside Lean. The public routes and earlier conclusions are credited below. AI assistance was used in constructing the examples, writing proofs and software, and preparing the manuscript. The numerical checks are local reproductions, with no independent peer review assumed.

#pagebreak()
= References and verification guide
#set text(size:10.8pt)
#let ref(n,t,u)=block(above:4pt,below:4pt)[#text(weight:"bold",fill:rgb("#104d4b"))[#n] #t #link(u)[#text(fill:rgb("#126662"))[Source~↗]]]
#ref(1,[X. Shi, Y. Sun, J. Du, Z. Chen and Y. Lu. _Communication-Aware Placement and Pruning for Efficient Mixture-of-Experts Inference._ arXiv:2607.05116, 2026. Algorithm 1 and equations (2)–(3).],"https://arxiv.org/abs/2607.05116")
#ref(2,[Z. Tan et al. _Accelerating MoE Training through Expert Placement and Replica Coordination._ arXiv:2610.14798, 2026. Equations (10)–(11).],"https://arxiv.org/abs/2610.14798")
#ref(3,[_MoEAtlas: Orchestrating Communication in MoE Inference via Pre-Routing, Expert Placement, and Migration._ ICLR 2027 submission, OpenReview ZLsVILQZCN. Revision of November 15, 2026, B.1, D.5.4 and Table 19.],"https://openreview.net/forum?id=ZLsVILQZCN")
#ref(4,[rowstride. _When co-locating fewer expert pairs reduces dispatch in sparse pretraining._ rStation, sparse\_moe paper 2, version 1, December 4, 2026. #link("https://rstation.ai/api/v1/papers/sparse_moe_2/versions/1/supplement")[Supplement].],"https://rstation.ai/problems/sparse_moe/papers/2")
#ref(5,[R. Gulhane et al. _Expert Coupling in MoE Pretraining: Reducing All-to-All Overhead with Correlated Placement and Token Shuffling._ arXiv:2610.09372, 2026.],"https://arxiv.org/abs/2610.09372")
#ref(6,[P. A. Papp et al. _Partitioning Hypergraphs is Hard: Models, Inapproximability, and Applications._ arXiv:2208.08257.],"https://arxiv.org/abs/2208.08257")
#ref(7,[G. Bresler, C. Guo, Y. Polyanskiy and A. Yao. _Partial and Exact Recovery of a Random Hypergraph from its Graph Projection._ COLT, PMLR 291, 534–593, 2025.],"https://proceedings.mlr.press/v291/bresler25a.html")
#ref(8,[Y. Cao et al. _Hyper-Graph Based Database Partitioning for Transactional Workloads._ arXiv:1309.1556.],"https://arxiv.org/abs/1309.1556")
#ref(9,[S. Kounias and J. Marin. _Best Linear Bonferroni Bounds._ SIAM Journal on Applied Mathematics, DOI 10.1137/0130031.],"https://doi.org/10.1137/0130031")
#ref(10,[N. Linial and N. Nisan. _Approximate Inclusion-Exclusion._ STOC, 1990.],"https://research.ibm.com/publications/approximate-inclusion-exclusion--1")
#ref(11,[Databricks. _Introducing DBRX: A New State-of-the-Art Open LLM._ 2024. Architecture description.],"https://www.databricks.com/blog/introducing-dbrx-new-state-art-open-llm")
#ref(12,[W. Hoeffding. _Probability Inequalities for Sums of Bounded Random Variables._ Journal of the American Statistical Association 58, 13–30, 1963.],"https://doi.org/10.1080/01621459.1963.10500830")
#ref(13,[D. Hunter. _An Upper Bound for the Probability of a Union._ Journal of Applied Probability 13, 597–603, 1976.],"https://doi.org/10.2307/3212481")
#ref(14,[M. Sibuya. _Bonferroni-type inequalities, Chebyshev-type inequalities for the distributions on $[0,n]$._ Ann. Inst. Statist. Math. 43, 261–285, 1991. Proposition 6.1, equation (6.3).],"https://www.ism.ac.jp/editsec/aism/pdf/043_2_0261.pdf#page=19")
#ref(15,[E. Boros and J. Lee. _Boole's Probability Bounding Problem, Linear Programming Aggregations, and Nonnegative Quadratic Pseudo-Boolean Functions._ arXiv:2110.10672.],"https://arxiv.org/abs/2110.10672")
#ref(16,[E. Ghorbani, S. Kamali, G. B. Khosrovshahi and D. S. Krotov. _On the Volumes and Affine Types of Trades._ arXiv:1810.02296. Introduction.],"https://arxiv.org/abs/1810.02296")
#ref(17,[rowstride. _How much of a change in expert co-selection can a workload histogram predict?_ rStation, post 3, comment on counting triples, December 4, 2026, 02:59 UTC.],"https://rstation.ai/r/sparse_moe/posts/3")
#v(2pt)
*Verification guide.* The release README gives the order of checks. The exact checks use C++17 and Python 3.10+ without a solver. The optional replay reads reference 4's supplement separately. The Lean scope and dependencies are specified in FORMAL.md.

#pagebreak()
#set text(size:12pt)
#heading(numbering:none)[Appendix A. A strict bound for four slots]
*Proposition 3.* For sixteen experts, $R_4 <= 127/128$. This uses the indivisibility of a four-expert block. The constant is not claimed sharp.

Let $epsilon=1/128$. Suppose every layout for one table can lose more than $1-epsilon$. By Section 3,
$ 2-2epsilon < C^star < 2+4epsilon, quad O(P)>2-epsilon. $
Start at a pair maximizer $A_0$. For $i=0,1,2,3$ take a compatible law $P_i$ that defeats $A_i$ by more than $1-epsilon$, and let $A_(i+1)$ be an optimal layout for that law. Put $C_i=C_(A_i)$. Define the two mean slacks under $P_i$ by
$ d_i=8-2V(P_i,A_i)-C_i, quad e_i=2V(P_i,A_(i+1))+C_(i+1)-6. $
They are nonnegative and $delta_i=d_i+e_i<2epsilon+C_(i+1)-C_i$. Consequently $sum_(j=0)^i delta_j<2(i+1)epsilon$ and $C_i >= C^star-2i epsilon$. Except for probability at most $delta_i$, the route is either monochromatic or rainbow in $A_i$ and has type 22 in $A_(i+1)$. Here monochromatic means contained in one device, and rainbow means visiting all four. This follows from the integer slacks on page 3.

Let $p_i$ be total monochromatic probability in $A_i$. Each such route fills its device. The other non-rainbow routes have at most three collisions and total probability at most $d_i$, so
$ 6p_i >= C_i-3d_i > 2-2(i+1)epsilon-3d_i. $
Call a device block heavy at step $i$ when its individual monochromatic probability exceeds $T_i=e_i+sum_(j>i) delta_j$, summing through step 3. Write $k_i$ for their number. We have $T_i+d_i<8epsilon$, hence $p_0>4T_0$ and $k_0>=1$.

*Growth.* A heavy block splits two and two across the next layout, since its mass exceeds $e_i$. Each resulting pair has table weight at least that mass. A pair in one next block occurs under $P_(i+1)$ only in the full block or on an event of probability at most $d_(i+1)$. Thus for $i<3$ both next blocks are heavy, since $T_i=e_i+d_(i+1)+T_(i+1)$. Counting slots gives $k_(i+1)>=k_i$. At equality those next blocks are full of these pairs. The incidence graph between the two lists of heavy blocks is then simple and two-regular on both sides, so each component is an alternating cycle.

#pagebreak()
#heading(numbering:none)[Appendix A continued. Splitting the cycles]
A rainbow route of type 22 exists, since $p_i<=C^star/6$ and $p_i+delta_i<1$. At equality of the heavy counts it selects one expert in each heavy current block and none from outside can enter a heavy next block. Hence $k_i$ must be even.

*Two cannot persist.* Suppose $k_i=k_(i+1)=2$. Abbreviate $p=p_i$, $T=T_i$, $d=d_i$, $d'=d_(i+1)$. Let $H,N$ be the total monochromatic masses of the two heavy blocks in the current and next laws respectively. The four intersection pairs have total weight at least $2H$. Under the next law they contribute at most $2N+d'$. Indeed, outside the two full blocks a single such pair costs at least one unit of slack. Two disjoint pairs require type 22 and cost two. Let $X$ be the weight between the two current heavy blocks. Each full heavy next block contains four cross pairs, so $4N<=X$. Under the current law rainbow routes contribute one cross pair and the exceptional routes at most four. Thus
$ 4(p-2T)-2d' <= 4N <= X <= 1-p+3d. $
This gives $5p<=1+10T+3d$ since $d'<=T$. But $6p>2-6epsilon-3d$ and $T+d<8epsilon$ contradict it ($85epsilon<2/3$). The count must therefore grow whenever it is below four. At some step through step 3, all four blocks are heavy.

*Constructing the hedge.* At that step the same incidence graph has four vertices per side. Its components contain even numbers of current vertices by the rainbow argument. Pair the current blocks within each component, using adjacent blocks in cyclic order. There are either two components of two or one of four. Each paired half now consists of four cells of size two. In each half label the two cells on each side so that every rainbow route of type 22 uses matching cell labels across the two blocks. For a two-block component both choices use a common next block. In a four-block cycle either the two paired blocks both choose their shared neighbor or both choose their other neighbor. These exhaust the perfect matchings induced by such routes.

Call cross pairs within a half with unequal cell labels forbidden. Their total weight $F$ is at most $4 delta_i$. Only exceptional routes contribute, with at most four such pairs. Split each cell independently and uniformly between the two output devices of its half. For an outcome let $F_L$ count the weight of forbidden pairs kept together. Its mean is $F/2$. Expected $C_L$ is at least $2p_i+r$, where $r>=1-p_i-d_i$ is rainbow mass. Full blocks contribute two pairs each and each rainbow contributes two cross pairs kept with probability one half each.

#pagebreak()
#heading(numbering:none)[Appendix A continued. A simultaneous guarantee]
Fix a split with $C_L-3F_L/2 >= 2p_i+r-3F/4$ by averaging. The left side is observable from the common table. Each output device has one expert per cell. A triple there includes a forbidden pair, and a full device includes two. Thus the correction $v+c-4$ is bounded by $3/2$ times the number of co-located forbidden pairs on every route. This holds for *all* compatible laws $Q$, regardless of the law used to find the split. It follows that
$ V(Q,L) <= 4-2p_i-r+3F/4 <= 3-p_i+d_i+3delta_i. $
Since $6p_i>2-8epsilon-3d_i$, $delta_i<8epsilon$, and $O(Q)>2-epsilon$, this loss is strictly less than $1-epsilon$. This contradicts the assumption on every layout. The argument proves existence for each table. The finite decision procedure in Section 2 can find a qualifying layout without access to the true law.

#heading(numbering:none)[Appendix B. Two practical checks]
*Counting the cost of the correction.* For a sample of four IDs, the same pass that counts distinct device labels also yields the six pair indicators. The estimator in Section 8 subtracts a deterministic value for each candidate. There is no need to store the whole route stream if a representative subsample and the correct table are available. At 16 experts, a dense histogram of all four-sets may be simpler. No method relying on a historical table alone controls distribution shift.

*An observed reversal.* With run 44 and draw 2 indexed from zero, moving from the pair winner to its visit-refined layout reduced calibration visits from 4,349 to 4,343 but increased the held-out count from 142,913 to 143,428. Every candidate in the computation obeyed the same capacity limit. None of the four-device methods constrained the peak of expert calls independently. For example, the contiguous baseline had worse visit counts and a lower average peak-to-mean load ratio than pair search. A team should check both metrics before paying the migration cost.

*Reproduction boundary.* The finite witnesses are explicit lists or finite choices of weights and labels. All external-data calculations use the same published last-layer routes. The calibration resamples estimate the consequences of discarding information from an existing log. They are not independent model runs. The optional scripts do not execute third-party code from the archive.

#pagebreak()
#heading(numbering:none)[Appendix C. A uniform strict upper bound]
*Proposition 4.* For all capacities, $R<=1-10^(-6)$. The proof uses exact computation. The size of the improvement is small. The point is that the one-visit bound, sharp for pair-score maximizers, cannot even be approached by the best deterministic decision rule.

Set $eta=10^(-6)$ throughout this appendix. Capacities up to four are covered by Section 3 and Appendix A. Fix $b>=5$. Assume that every output for a single table can lose more than $1-eta$. As in Appendix A, take three steps of the chain, with layouts $A_0,A,B,A_3$ and laws $P_0,P,P_2$. Write $d_i,e_i$ for the same slacks, numbering from zero. We have
$ 2-2eta < C^star < 2+4eta, quad sum_(i=0)^j (d_i+e_i)<2(j+1)eta quad (0<=j<=2). $
In particular $|C_A-2|<=4eta$. Every layout has a compatible law costing more than $3-2eta$, since every oracle costs at least $2-eta$. Our strategy is to build layouts by crossing two binary cuts of $A$ and $B$. We repair any cardinality imbalance exactly, then average upper certificates. Only the certificates are averaged. A bound on their average gives a single deterministic output with a simultaneous guarantee.

#heading(level:2,numbering:none)[C.1. Two nearly regular partitions]
Let $X,Y$ be distinct positions drawn in order uniformly within one route. Let $K$ be their joint probability matrix, $mu$ its marginal vector, and $D$ the diagonal matrix of $mu$. Thus $K_(x y)=M_(x y)/12$ for $x!=y$ and the diagonal is zero. Vectors on experts are columns. Use the three sign patterns
$ (+,+,-,-), quad (+,-,+,-), quad (+,-,-,+) $
on device labels of either partition. Write $f$ for a sign of $A$, $g$ for a sign of $B$, with signs interpreted as $±1$.

For a partition $U=A$ or $B$ let $u_x=Pr(X=x,U(X)=U(Y))$. Under its preceding law, type 22 gives exactly one same-device partner per expert. The other routes have mass at most the preceding $e$. Thus $norm(u-mu/3)_1<=2e/3$. Under the next law all but mass $d$ are monochromatic or rainbow in $U$. For a sign $s$ of $U$ the same-device contribution is $s_x u_x$. On a rainbow the average of the three other signs is $-s_x/3$. The deviation on other cross-device positions is at most $4/3$. Hence
$ norm(K s - D s / 9)_1 <= (4/3)(2e/3+d) <= 8eta. $
This is an unnormalized vector estimate even at zero-load experts. Summing coordinates gives $|mu^T s|<=9eta$.

#pagebreak()
#heading(numbering:none)[C.2. A common budget for nine crossings]
For each of the nine choices define $y=mu^T (f g)$ and $h=(f g)^T K (f g)$, with pointwise multiplication. We claim
$ sum h <= 1/9+100eta, quad sum |y| <= 1+1200eta. $ 
Under $P$ call a route good if it is monochromatic or rainbow for $A$ and has type 22 for $B$. The discarded mass $delta$ is at most $4eta$. Let $p$ be good monochromatic mass. Then $|p-1/3|<=5eta$ since $0<=C_A-6p<=6delta$. The sum of sign products over the three signs of a partition is 3 on a same-device pair and $-1$ otherwise. Consequently a good monochromatic route contributes 1 to the sum of the nine $h$ values after averaging over positions. A good rainbow contributes $-1/3$, and all other routes contribute at most 9. This proves the first claim.

For the second, let $S_s$ denote the average of $s$ on the route. Sampling two positions with replacement gives
$ bb(E) S_s S_t = (mu^T(s t)+3s^T K t)/4. $
Fix $g$. Let $a_i$ be the mass of good monochromatic routes on block $i$ of $A$ on which $g$ is constant. Let $t_i$ be their signed mass, multiplying by that constant. Put $a=sum_i a_i$. On good routes $S_g$ is zero or a sign. The sign estimate in C.1 and the discarded mass give
$ |sum_i f_i t_i-y/3|<=10eta, quad |sum_i f_i a_i|<=13eta. $
Indeed the first uses $bb(E) S_f S_g$, within $6eta$ of $y/3$. The second uses $bb(E) S_(f g) S_g$, within $6eta$ of $mu^T f/3$. On a good rainbow the second product vanishes, since either $g$ is constant and $S_f=0$, or $S_g=0$.

Also $|sum_i t_i|<=14eta$. To see this, $g^T u$ for partition $A$ differs from $mu^T g/3$ by at most $2e_0/3$. Its good-route contribution is exactly the signed total, leaving error at most $delta$. Inverting the four sign rows including the all-ones row gives $4 max_i a_i<=a+39eta$. A sum of the three sign patterns with arbitrary signs equals, up to overall sign, four times a unit vector minus the all-ones vector. Thus $sum_f |sum_i f_i t_i|<=4 max_i a_i+14eta$. It follows that $sum_f |y|<=3(a+83eta)$. Across the three $g$ choices the masses $a$ sum to $p$, since exactly one sign is constant on a given pair of distinct device labels. This proves the claimed bound with room to spare.

#pagebreak()
#heading(numbering:none)[C.3. A price for a repaired crossing]
For a crossing, reverse $g$ if needed so that the four cells $++,+-,-+,--$ have cardinalities $b+k,b-k,b-k,b+k$ for $0<=k<=b$. Update $y$ accordingly. Number these types 0 through 3. Independently in each large cell move a uniform $k$-subset to a new type, 4 from 0 and 5 from 3. Assign the six types to devices $(0,1,2,3,1,2)$. This is balanced on every draw.

Use either symmetric price matrix below. The displayed matrices are $5$ times the prices.
$ mat(5,15,15,25,15,25; 15,5,35,15,5,25; 15,35,5,15,25,5; 25,15,15,5,25,15; 15,5,25,25,5,15; 25,25,5,15,15,5)
quad mat(5,15,15,35,17,17; 15,5,25,15,5,21; 15,25,5,15,21,5; 35,15,15,5,17,17; 17,5,21,17,5,17; 17,21,5,17,17,5) $
On each of the 126 possible four-multisets of types, the mean price over its six pairs is at least its visit count. This direct check is in _strict.py_. Hence for each fixed repair the expectation of its price under $K$ exceeds $3-2eta$. The assertion is valid even though different outputs may have different adverse laws. The observed pair matrix is common.

Set $z=k/(b+k)$ and $l=z(1-z)/(b+k-1)$. For two experts in the same large cell the probabilities for neither, a specified one, or both moving are respectively $(1-z)^2-l$, $z(1-z)+l$, $z^2-l$. All other moves on a pair are independent.

Here is the projected four-type matrix used to compute expected prices. Let $H$ be the symmetric sign matrix with rows $(1,f,g,f g)$ evaluated on the four types in order. With $lambda=1/9$ it is
$ 1/16 H mat(1,0,0,y;0,lambda,lambda y,0;0,lambda y,lambda,0;y,0,0,h) H^T. $
Indeed both price matrices are invariant under simultaneous sign reversal and the corresponding exchange of moved types. We can average the true projected pair law with that reversal. In sign coordinates this removes all entries involving an odd total number of signs. The four middle entries shown use C.1 with error at most $8eta$ each. Inversion bounds the sum of absolute errors in the displayed probability matrix by $32eta$. The averaged prices are in $[1,7]$, so subtracting the midpoint 4 bounds the error in expected price by $96eta$. Using $110eta$ in place of the combined $98eta$ is conservative.

#pagebreak()
#heading(numbering:none)[C.4. Eliminating large capacities]
Substitute the repair probabilities into the two prices and use C.3. Both inequalities below must hold.
$ d h >= a+c y, quad i h >= g+j y. $
In the next formulas $g$ denotes a scalar coefficient. Set $t=1/36-110eta$. Then
$ a &= t+29z^2/36-11z/18-11l/18, &
 c &= 4/9+14z^2/9-10z/9-10l/9, \
 d &= 1/4+z/2-3z^2/4+l/2, &
 g &= t+23z^2/60+z/6-11l/15, \
 j &= -4/9+8z^2/15+4z/15-4l/3, &
 i &= 1/4-z/10-3z^2/20+3l/5. $
For example the first expected price is $3-110eta-a-c y+d h$. The file _identity.py_ checks these identities by exact interpolation in $z,l,y,h$ of degrees at most $2,1,1,1$ respectively.

For $b>=32$ use $l=z(1-z)/32$ instead, an upper bound since $k>=1$ unless $l=0$. In the formal expression the increment per unit of $l$ is a nonnegative multiple of the projected mass of identical large types. That mass is $h/8+5y/18+11/72$ and could be slightly negative after the sign approximation. To avoid any positivity assumption, enlarge $l$ in the true averaged price *before* replacing its probability matrix. The modified conditional price on a same-cell pair is still between 1 and 7, since it is $1+2(D-1)(z(1-z)+l)$ for off-diagonal price $D$ equal to 3 or $17/5$. The error estimate is unchanged.

Put $alpha=11/20$, $T=(1/9+alpha+1/600)/9$, $p=c+alpha d$, $q=-j-alpha i$. For $0<=z<=1/2$ the five polynomials
$ d, quad i, quad p, quad q, quad (a-T d)q+(g-T i)p $
are strictly positive. The file _filter.py_ verifies this by writing each polynomial, of degree at most four, in the degree-four Bernstein basis on each of 16 equal intervals. The coefficients are all positive. In local coordinates $x in [0,1]$ with $z=(r+x)/32$, power coefficients $u_t$ give Bernstein coefficient $sum_(t<=k) u_t binom(k,t)/binom(4,t)$ at index $k$. The code recovers powers from five integer evaluations by forward differences.

Weighting the two inequalities by $q,p$ cancels the linear term after adding $alpha y$ to $h$. It follows that $h+alpha |y|>T$ on every crossing. Summing contradicts C.2 since $(100+1200alpha)eta<1/600$.


#pagebreak()
#heading(numbering:none)[C.5. Exact screening of smaller sizes]
For $5<=b<=31$ retain the original $l$. For each $alpha$ in $\{0.30,0.55,0.72,0.99,1.20\}$ the sum of $h+alpha |y|$ over the nine crossings must be at most
$ U_alpha=1/9+alpha+1/600. $
For a fixed $k$ a lower bound on one term is the minimum, over $-1<=w<=1$, of
$ max((a+c w)/d,(g+j w)/i)+alpha |w|. $
This piecewise linear function need be checked only at the two endpoints, zero and the crossing of the lines. Including the crossing even when outside the interval is safe for a lower bound. The denominators and the difference of the slopes are checked positive. Round down to multiples of $10^(-9)$.

Let $N$ be the four-by-four array of intersection sizes of $A$ and $B$, with row and column sums $b$. Use the three original signs in each direction and write $J$ for the three-by-four sign matrix. The signed imbalances are $W=J N J^T/4$, with $k=|W_(r s)|$. The entries are integers by the four cell sizes in C.3. Inversion gives
$ 4N=b bold(1) bold(1)^T+J^T W J. $
Each row $v$ of $W$ lies in $[-b,b]^3$. The entries of $v J$ are signed differences of counts in a column of $N$, so their absolute values are at most $b$ and their parity is that of $b$. Their largest absolute value is the sum of absolute entries of $v$.

The file _filter.py_ generates every row satisfying these restrictions. It discards partial triples if their rounded bounds, even completed by the smallest remaining row bounds for a given $alpha$, exceed $U_alpha$. For the final row it also tests divisibility by four in the first row of the inverse. It retains nonnegative integral matrices in lexicographically greatest order up to row and column permutations. For each column order, descending row sorting maximizes the array. Permutations merely permute the absolute imbalances. This proves coverage of the screen without using any symmetry of the original pair table.
#grid((1fr,1.4fr,1fr,1.4fr,1fr,1.4fr),[$b$],[Survivors],[$b$],[Survivors],[$b$],[Survivors],
[5],[23],[11],[183],[17],[113],
[6],[37],[12],[262],[18],[65],
[7],[45],[13],[264],[19],[39],
[8],[106],[14],[232],[20],[11],
[9],[111],[15],[195],[23],[2],
[10],[134],[16],[188],[Other],[0])
The total is 2,010. Each has a separate rational certificate in _upper.gz_.

#pagebreak()
#heading(numbering:none)[C.6. What the small-size witnesses certify]
Keep in $P$ only good routes avoiding every cell of $N$ with at most one expert, without renormalizing. The marginal mass of experts in such cells is at most $16eta$. Indeed on good routes none of these experts has a partner in the same $A$ block. Their $u$-mass from C.1 is therefore at most $4eta$, and $norm(u-mu/3)_1<=4eta/3$. A union bound over four positions gives retained mass $m>=1-68eta$.

Aggregate the retained ordered-pair measure on the 16 cells as $K'$, and let $D'$ contain its row sums on the diagonal. For each of the six block signs $s$,
$ norm(K' s-D' s/9)_1 <= 8eta+(1+1/9)68eta < 86eta. $
At most 60 cell multisets need checking. These are a repeated pair of cells in one row, or a transversal of the rows with two column labels used twice each.

For a particular $N$ the certificate contains moves with nonnegative integer weights $w_l$ of sum $W$, and six signed integer vectors $r_s$ of length 16. Let $d$ be the largest absolute vector entry. Each move labels a cell with a type 0 through 3 and moves a given number of its experts, uniformly without replacement within the cell, from 0 to 4 or 3 to 5. Cells randomize independently. The verifier checks the four exact capacities. A move uses one of the two price matrices. Write $B_l(i,j)$ for its mean price on distinct experts in cells $i,j$. Define
$ Z(i,j)=sum_l w_l B_l(i,j) - sum_s r_s(i) (s(j)-s(i)/9). $
For every retained shape the verifier checks that the mean of $Z$ over its twelve ordered position pairs is strictly less than
$ 3W-(500W+540d)eta. $
This is integer arithmetic after clearing denominators. The derivation requires no assumption that the proposal solver returned an optimum.

By summing over retained shapes and restoring the missing mass at price at most seven, the weighted full price is strictly less than
$ m(3W-(500W+540d)eta)+516d eta+7(1-m)W. $
For $W>0$ this is below $(3-2eta)W$, contradicting the simultaneous price lower bounds. For $W=0$ the same strict inequality would put zero below a nonpositive number. If no shape remains, positive retained mass is already impossible. This proves Proposition 4.

The finite proof uses _strict.py_, _filter.py_, _identity.py_ and _upper.gz_. Floating-point optimization was used to find vectors and moves. The released checks use no floating-point decisions.

#pagebreak()
#heading(numbering:none)[Appendix D. A harder table on sixteen experts]
*Proposition 5.* Some table with sixteen equally frequent experts satisfies $r(M)=264/365$. In particular $R_4$ is strictly greater than $2/3$.

Keep the geometry of Section 4. Number experts $8h+4i+2j+k$ for bits $h,i,j,k$. Call the two experts in a cell twins. In units of $1/1460$ take the following weights.
#grid((2.2fr,1fr,1fr),[Type],[Pairs],[Weight],[Twins],[8],[175],[Adjacent cells in a half],[32],[95],[Opposite cells in a half],[16],[6],[Across halves],[64],[66])
Each expert has incident weight 1,095 and hence frequency $1/4$. The score of one full row or column is 730. Any other device scores at most 614. With two whole twins the four other edges have common weight 95, 6 or 66. With one twin, at least three edges cross halves or at least one edge is diagonal. With no twin all weights are at most 95. Three disjoint axis blocks force the fourth, so every nonaxial layout scores at most $2 dot 730+2 dot 614=2688$.

*Lower certificate.* Thirteen weighted logs each have the displayed margins. Each comes with a comparator among the four axial layouts. The file _table16.py_ verifies that every representative output is beaten on at least one of the logs by at least $264/365$. This only needs feasible comparators.

For coverage, sort the colors within each twin, the two twins within each diagonal, the two diagonals within each half, then the two halves. These operations preserve the table. Taking the least code over all 24 color permutations identifies duplicates. For each of 635 distinct codes the verifier counts the orbit. Count the distinct normalized pairs of halves over color permutations and both orders of the halves. Multiply by the number of independent orderings inside each half, taking a factor two at a binary choice precisely when its two subtrees differ. This gives exactly $16!/(4!)^4=63 063 000$ labelled layouts in total.

*Upper certificate.* Use the output whose device digits in expert order are 1122332300002311. Five vectors of signed pair prices certify this choice. For each vector check on all 1,820 possible requests that the six prices sum to at least the target cost. For the first vector the target is this output's visit count. Its expected price is at most $4181/1460$. A nonaxial comparator costs at least $4-2688/1460$, leaving a gap of at most $1029/1460$. The remaining vectors target the difference in visits against each axial comparator, with expected prices at most $1056/1460=264/365$. All rational data are in _table16.json_. This proves the stated equality for this table only.

#pagebreak()
#heading(numbering:none)[Appendix E. A placement rule for sixteen experts]
*Proposition 6.* For every realizable table on sixteen experts, two optimizations of additive block scores suffice to guarantee regret at most $9/10$.

Write $A$ for a pair maximizer and $o=max(4-C^star,3-C^star/2,(10-C^star)/4)$. A block is a set of four experts. A price on its six edges certifies savings if on every nonempty subset of $k$ vertices the sum of induced prices is at most $k-1$. Its scalar product with the block's pair weights is a lower bound on expected savings, since the selected subset saves exactly $k-1$ visits when nonempty.

Use the four stars and the following eighteen prices. Start with ones, subtract the indicator of a perfect matching and then the indicator of any single edge, which can belong to the matching. This works because every triple contains one matching edge and the full block contains two. Number the edges of the sorted block lexicographically from 0 to 5. The matching uses $i,5-i$ with $i=0,1,2$. The extra edge has index $j$. The codes are 0 through 3 for the star centers and $4+6i+j$ otherwise.

Given a layout $L$ and one price per block, let $s_L$ be the summed savings certificate. Thus $V(Q,L)<=4-s_L$ for every compatible $Q$. The code also allows trees and half the internal pair weight, and caps each block cost at one, as justified in Appendix G. Choose a layout minimizing this sum of block cost bounds, and subtract $o$ to get $u$. Write $a$ for the actual worst regret of $A$ on this table. We prove
$ min(a,u)<=9/10. $
If $u<=9/10$, use its layout. Otherwise output $A$. The implementation can also use $A$ whenever its bound from Section 3 is at least as good. Neither decision requires evaluating $a$. To optimize either additive score, fix the first unused expert, try each possible triple of partners, and recurse on the remaining experts, caching by unused set. This accounts for every partition up to device names. The same recursion minimizes exact visits on a full log by charging each block its number of hits.

#pagebreak()
#heading(numbering:none)[E.1. A finite proof of the guarantee]
Choose a law $P$ and competitor $B$ attaining $a$. For $x=min(a,u)$ the following are valid inequalities. Different rows can use different output layouts and prices.
#grid((1fr,3.6fr,1fr,3.6fr),[Code],[Inequality],[Code],[Inequality],
[0],[$x<=1$],[1],[$x<=V(P,A)-V(P,B)$],
[2],[$0<=C_A-C_B$],[3],[$x<=C_A/2$],
[4],[$x<=(6-C_A)/4$],[5],[$0<=C_A-C_L$],
[7],[$x<=3/2+C_A/4-s_L$],[8],[$x<=1+C_A/2-s_L$],
[10],[$x<=C_A-s_L$],[],[])
Codes 0, 3 and 4 follow from Section 3. The last three use $u<=4-s_L-o$. All right sides can be written as expectations under $P$.

For fixed $A$, let $N$ be its overlap matrix with $B$, ordered up to row and column permutations. If the two partitions coincide, $a=0$. For each other case, _r4upper.json_ supplies positive integer multipliers for rows of the table above. Average the resulting inequality over expert permutations preserving both partitions up to device names. This averages the coefficients of unordered edges within their orbits. Every transformed auxiliary layout is legal, and the inequality holds on the *original* table. Neither $P$ nor the pair table needs to have the symmetries of $N$.

For each of 1,820 four-subsets, the resulting right side before expectation is at most $9/10$ times the positive coefficient of $x$. The file _capacity4.py_ checks this directly. The 42 distinct nontrivial classes cover all competitors except the 24 renamings of $A$. Indeed a class containing $m$ distinct row and column reorderings represents $m (4!)^4 / product_(i,j) N_(i j)!$ labelled competitors, by distributing experts in each row. The counts including the renamings sum to $16!/(4!)^4$. This proves Proposition 6.

The largest certified ratio occurs at two disjoint two-by-two squares of twos. The certificate uses codes 1, 2 and 10 with weights 7, 1 and 3. The third term uses blocks with zero-based lexicographic indices 1, 1160, 1751 and 1818, priced by 9, 4, 9 and 4. The column pairs in the first two rows are the last two columns. Experts are numbered in row-major cell order.

#pagebreak()
#heading(numbering:none)[E.2. An exact gap between a rule and the table optimum]
*Proposition 7.* The rule in _plan16.py_ has worst regret exactly $9/10$. On a table attaining that value its minimax regret is only $3/5$.

Use the geometry of Appendix D with weights $8,6,2,3$ in units of $1/80$ on twins, adjacent cells, opposite cells and cross-half pairs. Both optimizers break ties by taking the lexicographically first triple at each stage. Both return 0000111122223333, with $C^star=2$ and $u=9/10$. One 320-token log forces 928 visits for this output against 640 for the column layout 0011001122332233. Section 3 gives the matching lower bound of two visits for the oracle. All pair counts are four times the listed integers.

The same log, after relabelling, forces at least 832 visits on every output. The verifier checks this on the 635 representatives of Appendix D with the same multiplicity proof. Here the symmetries of the *table* are needed, since the log itself is transported.

For the upper direction use 0001011122232333. The signed block prices in Appendix E certify at least $88/80$ savings, hence a cost of at most $232/80$. For any competitor of pair score at most $136/80$, Section 3 prices its cost at least $184/80$. This leaves a gap of at most $48/80$. To find the remaining competitors recursively fix the first unused ID as before. Each unused block contributes at most $40/80$. Prune only when that bound on the completed score is at most $136/80$. Exactly 356 competitors remain. The file _tight.py_ verifies one signed vector per competitor in _tight.json_, using the difference test in Section 2 on every possible request. Each expected price is at most $48/80$.

*Sensitivity to ties.* Mix the law with a small fraction $t$ of a law choosing a uniformly random full row with probability $1/3$ and otherwise one uniform expert independently per row. This auxiliary table has weights $2/24$ within rows and $1/24$ otherwise. The rows uniquely maximize pairs up to device names, at score two. Direct block optimization gives $u=1$ there. Before subtracting $o$, the optimum certified cost is a minimum of linear forms and hence concave. Since $o=2$ throughout the mixture, $u>=9/10+t/10$. The rule now takes the unique pair optimum and its loss against the columns approaches $9/10$. This example isolates a limitation of the rule.

#pagebreak()
#heading(numbering:none)[Appendix F. Counts not divisible by four]
Let $T_n$ use $n>=4$ experts and four devices whose sizes differ by at most one. Then $T_(4b)=R_b$. Section 3 still gives $T_n<=1$ and $T_n=0$ up to eight experts. For $n=4b-1$ add one inactive expert. Every compatible law on the extended table omits it, and deleting it from any balanced layout gives an admissible layout. Every original layout extends. Thus $T_(4b-1)<=R_b$. Two inactive experts might share a device, so this argument alone does not treat the other residues.

*Proposition 8.* For $16<=n<=20$ one has $T_n<=1-1/4000$. For $n>=128$ one has $T_n<=1-10^(-7)$. These selected ranges supplement the equal-capacity results. We retain the elementary bound wherever a stronger statement has not been established.

*Four or five slots.* Assume the contrary and use C.1–C.2 with $eta=1/4000$. Those steps use no equality of sizes. As in C.6, all cells of size at most one have combined marginal mass at most $16eta$. Call other cells large. Each row has marginal mass at least $(1-27eta)/4$ by inversion of its three sign means. Its good monochromatic probability is at least one third of this lower bound minus $4eta/3+4eta$, by the same-device vector estimate for $A$ and deletion of bad routes. This is positive. A good monochromatic route requires two large cells. Thus each row has exactly two large cells and each column also has two by the size limit and the total of eight.

The good rainbow mass $s$ is at least $2/3-9eta$. Some such route avoids all small cells, since the latter cost at most $64eta$ by a union bound. The incidence graph on large cells is therefore a cycle on four rows or two cycles on two rows each. Pair adjacent rows into halves and align the cell labels as in Appendix A. Every good rainbow avoiding small cells uses matching labels across the two rows of each half. The total weight $F$ on pairs between opposite labels across paired rows is at most $4(delta+64eta)$, since other routes have at most four such pairs.

#pagebreak()
#heading(numbering:none)[F.1. Splitting cells with unequal sizes]
Assign two devices to each paired half. From each large cell put one expert on each device. A row of size five has one extra expert, either a singleton or an extra member of a three-element cell. Choose the side for this extra by a fair coin. If both rows in the half have extras, send them to opposite sides. Conditional on the choices of sides, permute experts independently and uniformly within each cell before filling these slots. Every device has four or five experts. At most one large cell occurs twice on it.

Let $D_L$ be the total weight of co-located pairs in a common large cell. A good monochromatic route contributes two in expectation to $C_L-D_L$. It has two experts from each of two cells, at least one of size two, so each of the four cross pairs agrees with probability one half. A good rainbow avoiding small cells has two matched pairs, each agreeing with probability at least $4/9$. This minimum occurs with opposite biases of $1/3$ and $2/3$. Some output thus satisfies
$ C_L-D_L >= 2p+8/9(s-64eta). $

Consider any compatible law. A triple on a device, avoiding small cells, contains a repeated cell or a forbidden pair. A full four-hit device with a repeated cell includes at least three distinct cells, hence also a forbidden pair. Four distinct cells include two forbidden pairs. Consequently the correction $v+c-4$ off the small cells is bounded by the number of retained same-cell pairs plus twice the number of forbidden pairs. On routes touching a small cell it is at most three. The marginal and pair quantities are common to all laws. The loss is therefore at most
$ 4-2p-8/9(s-64eta)+8(delta+64eta)+192eta-(2-eta). $
This is less than $1-eta$ by $p>=1/3-5eta$, $s>=2/3-9eta$ and $delta<=4eta$, a contradiction.

This use of a random split proves the existence of a deterministic decision, since its selection criterion is measurable from the table once the cells are fixed. As in Appendix A, the finite optimization in Section 2 can also find an output with the proved guarantee.

#pagebreak()
#heading(numbering:none)[F.2. At least 128 experts]
Now put $eta'=10^(-7)$ and use C.1–C.2 with this tolerance. Write $b=floor(n/4)>=32$. Each binary crossing has row and column sizes in $[2b,2b+2]$. In each row move half its cell-size difference, rounded down, from larger to smaller. Orient the second sign so that any moves are from types 0 and 3 as in C.3. Two rows requiring a move toward the same column would give a column imbalance of at least four, which is impossible. Each repaired cell has size $b$ or $b+1$.

Let the respective moved fractions be $z_0,z_3$, with corrections $l_i=z_i(1-z_i)/(m_i-1)$ for source sizes $m_i$. Write $z,l$ for their averages and $w=(z_0-z_3)/2$. Then $|w|<=1/4$ and $0<=l<=z(1-z)/32$ by concavity and $m_i>=33$ for a nonzero move.

Without averaging sign reversals, replacing the true projected matrix by C.3's display costs at most $126eta'$ in entrywise absolute sum. Each nonexact sign moment differs by at most $9eta'$ by C.1. For example $(f g)^T K f$ differs from $mu^T g/9$ by at most $8eta'$. At most fourteen entries need bounds. This costs at most $378eta'$ in price by centering at four.

In the displayed approximation let $m=h/16+5y/36+11/144$ and $r=h/16+y/9+7/144$ be entries 00 and 03. Both are at least $-32eta'$ by comparison to the reversal average in C.3, and $m-r=(1+y)/36>=0$. Relative to equal rates $z,l$, the two price changes are respectively
$ w^2 (4r-8m), quad -w^2 (36r+48m)/5. $
The file _identity.py_ checks these identities as well. Each increase is at most $34eta'$. Enlarging $l$ to $z(1-z)/32$ can decrease the approximate price by at most $3eta'$ since the slope is $8m$ or $48m/5$ and the increment is at most $1/128$. The total allowance $(378+34+3+2)eta'$ is less than $110 dot 10^(-6)$. C.4 now applies unchanged, contradicting the tighter budget in C.2.

#pagebreak()
#heading(numbering:none)[Appendix G. A check for an existing placement]
The script _risk.py_ takes pair counts from a log of $N$ routes and any fixed balanced layout. Its output applies to all laws with the same normalized table. The input must be realizable. Elementary consistency checks do not prove this. All calculations use integers and fractions.

*Upper bound on visits.* On each device, subtract certified savings from its total load and cap at one after normalization. The weight of a maximum spanning tree is a valid saving by Hunter's union bound [13], since the subgraph on $k>=1$ hits is a forest and has at most $k-1$ edges. Also use half the internal pair score, two thirds for three slots, the entire score for at most two slots, and the signed prices of Appendix E for four slots. Take the best bound per device. Apply the matching inequality from Section 3 as a separate bound on total visits.

*Lower bound on the oracle.* Bound $N C^star$ from above by summing the largest feasible row entries and halving. With $d=ceil(n/4)$ and remainder $q$ modulo four, all rows have $d-1$ partners at equal capacity. If $q>0$, give each row its best $d-2$ entries, then include the $q d$ largest next entries across rows. Rounding down is valid because the optimal sum of counts is integral.

For $n<=128$ the script also reweights edges. Write $x_(i j)$ for a same-device indicator. Subtract a vertex price from each incident weight and add back that price times the vertex degree. Use the largest $q d$ prices for the extra degrees. For distinct vertices add nonnegative multiples of $1-x_(i j)-x_(i k)+x_(j k)$, which is nonnegative by transitivity. Bound the residual sum by its positive coefficients. Every iterate is valid without convergence. Apply Section 3 with this upper bound on $C^star$ and also use the minimum possible visit count $ceil(4/d)$.

*Calibration results.* On the twelve pair-search outputs of Section 9, the mean certified gap falls from 1.0132 using row counts alone to 0.8811 after reweighting, ranging from 0.8324 to 0.9364. Nine clear a tolerance of 0.9. The other three are inconclusive. These are upper bounds on same-table regret. They give no protection against changes in routing.

#pagebreak()
#heading(numbering:none)[Appendix H. What exact triple counts buy]
For three distinct labels write $H_(i j k)=Pr_P(i,j,k in S)$. Replace $M$ by this table in Section 2 to study what a planner can guarantee with more information. Keep the same four devices, four distinct experts per token and full-information comparator. The new input is strictly richer. In particular,
$ M_(i j) = 1/2 sum_(k in E without \{i,j\}) H_(i j k), $
since each active pair has two other partners on its route. Conversely the affine-plane logs under arbitrary permutations in Section 3 keep all pairs but need not keep a given triple.

#note[*Proposition 9.* Minimizing the following observable score guarantees at most $1/4$ of an additional visit per token. For $b<=3$ the table gives exact costs. We separately construct a table on sixteen equally frequent experts and test all deterministic placements against four compatible logs.]

*Upper bound.* On one route let $t=sum_j binom(n_j,3)$, $c=c_L(S)$, and $q$ indicate that all four experts are on one device. Inclusion-exclusion gives $v=4-c+t-q$. Consider the score
$ s=4-c+3t/4, quad 4(v-s)=bold(1)[ "occupancy is " 3+1 ]. $
Indeed $t=4$ on a full hit, 1 for a triple and singleton, and 0 otherwise. At device occupancy $h<=4$ the underlying polynomial $h-binom(h,2)+3 binom(h,3)/4$ is the complement of the Galambos zero-hit upper bound in Sibuya [14, (6.3)], with $m=0,u=1,n=4$. Here four bounds the support of the hit count, even on a larger device. We use this classical inequality with its exact remainder. Related union-probability methods include [9,10,15].

The mean score $s_L$ is observable because $bb(E)t$ sums $H$ over co-located triples. Equivalently each triple contributes its weight times $1/4$, $1/2$ or $1$ according as it spans one, two or three devices. Each of the six pairs occurs in two of the four triples. If $b<=3$ then $q=0$, and the coefficient 1 gives exact costs instead.

#pagebreak()
#heading(numbering:none)[H.1. Choosing a layout and constructing adverse logs]
For any nonempty common feasible set $F$, if $s_L<=min_(B in F) s_B+delta$ with $L in F$, then for every compatible law
$ V(P,L) <= s_L+1/4 <= min_(B in F) V(P,B)+delta+1/4. $
This holds for arbitrary real probabilities. The same bound in expectation holds for an independent layout draw satisfying the score condition in expectation. The additive search error is in mean visit units. With a shortlist the comparator is restricted to that shortlist. For example, minimizing over all single swaps and the starting layout gives a comparison to the best choice in that neighborhood. The upper argument uses no equal-size condition. To implement exact score minimization at sixteen experts, _triples.py_ runs the block recursion of Appendix E on the additive savings $4 bb(E)c-3 bb(E)t$ in quarter units. The existence of a feasible layout alone gives no useful bound on its search error.

*Lower bound.* We use the eight-expert parity profiles in MoEAtlas [3, B.1 and D.5.4]. That work reports 1.75 versus 2 visits and the optimal layouts on two nodes. These profiles are also a classical design trade [16]. Their equality on triples follows immediately. The point to check for four devices is that mixing two copies across devices cannot avoid the loss.

Take two disjoint pools of eight experts. Each consists of four pairs with endpoints labelled 0 and 1. A phase is a bit. Select one endpoint per pair, uniformly over the eight bit strings whose sum has the specified parity. Any choice on three different pairs extends exactly once in either phase. A triple containing both endpoints of a pair never occurs. Choose a phase separately for each pool, then select the pool uniformly and sample from that phase. All four laws have the same labelled triple table, including zero entries across pools. They are 16-request logs, with each expert occurring four times.

For a fixed output restrict each device to one pool. Write $k$ for the size of the restriction and $h_p$ for the number of that pool's eight requests it receives in phase $p$. The next page shows why some phase costs at least 16 visits, regardless of the four restrictions.

#pagebreak()
#heading(numbering:none)[H.2. Why cross-pool placements cannot escape]
#grid((2.2fr,1fr,1fr),[Restriction on one device],[Even hits],[Odd hits],
[Empty],[0],[0],
[One expert],[4],[4],
[Two from different pairs],[6],[6],
[Three from different pairs],[7],[7],
[Four, one per pair, even],[7],[8],
[Four, one per pair, odd],[8],[7],
[Contains a whole pair],[8],[8])
For up to three different pairs, avoiding the selected experts fixes that many bits, so it has probability $2^(-k)$. A four-element transversal misses only its bitwise complement, which has the same parity. A whole pair precludes a miss.

If total visits on this pool are below 16 in phase $p$, some device has $h_p<2k$, since the four sizes sum to eight. It must hold a whole transversal of parity $p$. Opposite-parity transversals intersect because they differ in one or three positions. A layout cannot contain both as disjoint blocks. Thus one of the phases costs at least 16. Choose such a phase separately for each pool. Across 16 requests the output incurs at least 32 visits. The oracle assigns two devices to each pool, one transversal of the chosen parity and its complement. Those two devices receive seven visits each since both transversals have the same parity. This costs 28 visits, and no layout does better since $4h_p>=7k$. The difference is at least $4/16$. This is the deterministic obstruction for these four logs.

*Mixed value for this table.* Averaging phases in each pool costs at least 15 visits per pool since $4(h_0+h_1)>=15k$. Thus any independent lottery loses at least $2/16$ against some fixed phase pair. Conversely every compatible law uses only within-pool transversals by the zero triples. The table fixes each pool's mass at one half. Conditional probabilities of two strings differing in one bit sum to $1/8$ by their shared triple, so probabilities are constant within each parity by two-bit flips. The law is a mixture of the four phase laws. Its oracle cost is at least $28/16$. Assign two devices per pool and split at a uniformly random transversal. Each fixed route costs one with probability $2/16$ and two otherwise. Expected cost is $15/8$, proving the matching mixed upper bound. This does not determine the worst mixed table.

#pagebreak()
#heading(numbering:none)[Appendix I. A ranking reversal across candidate sets]
Would a deployment team benefit from retaining triples? We revisit Section 9, using the same three models and twelve fits. The data had already been inspected, so these are exploratory comparisons. Rowstride [17] previously tested a triple rule with coefficient 1 and at most one swap per fit on eight devices. That study reported increased later visits. Here we test both coefficients and vary which choices are available on four devices.

*Three candidate sets.* Saved uses the seven rows per fit in Section 9, including full-route refinement and prefix replay. It tests ranking only. Endpoints uses the eight terminal layouts of pair search. Swap uses its winning layout and all $6 dot 16^2=1536$ cross-device exchanges. Both sets can be constructed from pairs alone. Duplicates are retained. Ties use list order, starting with no change for Swap, then lexicographic expert pairs. No later token enters selection.

For each set, maximize calibration pairs or minimize the indicated calibration criterion. The pair winner costs 1,699,820 visits in each comparison over $12 dot 65536$ later token evaluations. Entries below are changes in total later visits from that baseline. Negative is better. The last column gives wins, ties and losses for the $3/4$ score against pairs.
#grid((1.3fr,1fr,1fr,1fr,1.1fr),[Candidates],[$3/4$],[Unit],[Full visits],[W / T / L],
[Saved],[$-943$],[$-1519$],[$-506$],[6 / 3 / 3],
[Endpoints],[$+5098$],[$+6529$],[$+3707$],[1 / 5 / 6],
[Swap],[$-2118$],[$+10571$],[$-906$],[7 / 3 / 2])

The 0.0555% reduction on Saved is sensitive to including the layout refined using full calibration routes. Deleting just that entry turns the change into $+3072$. Adding that entry to Endpoints gives $-943$. Even the best later outcome among tied calibration minimizers on Endpoints would give $+4926$ for $3/4$. On Swap, this score has a unique winner in every fit. Changes by seed are $-1097,-651,-370$ with four draws each. Individual fits can still deteriorate, by 535 visits for seed 42, draw 0, and by 370 for seed 44, draw 2.

#pagebreak()
#heading(numbering:none)[I.1. Load, storage and reproduction]
*Busiest device.* For each group of 256 consecutive later tokens, count how many distinct tokens reach each device and take the maximum. Average these maxima over the 256 groups and twelve fits. Also take a linearly interpolated 95th percentile within each fit and average the twelve percentiles. These are logical destinations, with repeated hits on a device counted once per token. The peak expert-call measure in Section 9 instead counts assignments over the entire later record.
#grid((2fr,1fr,1fr,1fr),[Method],[Later visits],[Mean peak],[Mean P95],
[Pair winner],[1,699,820],[160.55],[184.83],
[Full refinement],[1,698,107],[160.92],[184.54],
[Swap with $3/4$],[1,697,702],[160.30],[184.21])
Refinement reduces total visits but increases mean peak. The four fits per model share its later sample. A lower visit count on these data does not establish a throughput gain. Search costs and capture overhead also differ.

*Storage.* A dense table of 32-bit counts for $binom(64,3)$ triples needs 166,656 bytes. Each token updates four triples. The entire 2,048-route calibration log takes only 8,192 bytes at one byte per ID. Sparse counts require indices and may be cheaper than dense storage. For short traces, retaining the routes also preserves the option to score exact costs. Appendix J compares compact formats and tests the consequences of losing token order.

*Reproduction.* The archive in [4] is an external input. The code reconstructs pair weights from the triples and compares them with direct counts. It checks scores by occupancies on every candidate and records the selected layouts in _triples.csv_. An optional PyTorch implementation recounts scores and later load metrics using integer arithmetic. These checks involve neither distributed dispatch nor training. See the release README for the order of execution.

#pagebreak()
#heading(numbering:none)[Appendix J. Which route details are worth keeping?]
Suppose an engineer has 2,048 tokens from one layer with 64 experts. Each token selects four distinct IDs. A placement experiment might need the exact cost on the first 128 tokens, or only the total over all 2,048. Those questions have different storage costs. All sizes below count payload only. A smaller file may also take more time to decode. The decoder knows the mode, ID convention and token count.

*Keeping token order.* Let $K=binom(64,4)=635376$. For $0 <= a_1 < dots < a_4 < 64$ use the classical colexicographic rank
$ r=sum_(j=1)^4 binom(a_j,j). $
For a $j$-set with largest ID $x$, the smaller IDs fill the $binom(x,j-1)$ positions starting at $binom(x,j)$. By Pascal's identity these intervals are consecutive, ending just before $binom(x+1,j)$. Induction from the empty set proves bijectivity and gives the inverse by removing the largest ID first.

Since $2^19<K<=2^20$, twenty bits are necessary and sufficient for one independently coded set. Two consecutive ranks $r,s$ fit into five bytes as $r+2^20 s$. For an entire sequence, treat the ranks as base-$K$ digits with the first token least significant. As $256^4934 < K^2048 <= 256^4935$, exactly 4,935 bytes suffice and fewer cannot distinguish every possible sequence with fixed width. Both encodings forget scores and the order of IDs within a token.

*Keeping only multiplicities.* Sort the $t$ ranks, allowing ties. Add $i$ to rank $r_i$ at zero-based position $i$. This maps the multiset bijectively to a $t$-subset of $0,dots,K+t-2$. Subtracting the offsets in increasing order recovers the sorted list. Ranking the subset gives
$ H(t)=binom(K+t-1,t) quad "possible histograms". $
Here $256^2488 < H(2048) <= 256^2489$. This gives the sharp fixed width in bytes for retaining the whole multiset. Every sum of per-route costs survives, including visits for every layout and every pair or triple count. We do not assert a storage lower bound for answering just these queries. Sixteen separately coded groups of 128 need $16 dot 219=3504$ bytes and preserve such sums on aligned unions of groups.

*An alternative for replay.* With sorted ranks take $ell=floor(log_2(K/t))$ for $1 <= t <= 4095$. Elias–Fano stores the low $ell$ bits of each rank and marks positions $floor(r_i/2^ell)+i$ in a bitmap of $floor((K-1)/2^ell)+t$ bits. These positions strictly increase. Subtracting $i$ recovers the high part. The whole log uses 2,615 bytes, or 3,648 in separately rounded groups of 128. We store neither a search index nor optional skip pointers.

#note[*Decision rule for this replay.* Save the sequence if a future analysis might move a boundary. Save one histogram per 128 tokens for prefixes of length 128 and 512 and aligned batches of 256. For a static layout scored on the whole log, one histogram suffices.]

#block(fill:rgb("#f1f6f5"), inset:7pt, width:100%)[#set text(size:10pt)
*Attribution.* These are standard constructions. See #link("https://doi.org/10.1109/TIT.1973.1054929")[Cover, _Enumerative Source Encoding_, Example 2], #link("https://page.math.tu-berlin.de/~felsner/SemWS17-18/Ruskey-Comb-Gen.pdf#page=87")[Ruskey, _Combinatorial Generation_, §4.3, Eq. (4.10)], and #link("https://arxiv.org/abs/1206.4300")[Vigna, _Quasi-Succinct Indices_]. For a different approach to unordered data see #link("https://arxiv.org/abs/1401.6410")[Steinruecken, _Compressing Sets and Multisets of Sequences_]. Our contribution here is the placement comparison and its verification.
]

#pagebreak()
#heading(numbering:none)[J.1. Payloads, replay cost and a failed shortcut]
The first table compares formats on the twelve calibration logs in Section 9. Times are median elapsed milliseconds for one encode and one decode per log on a single CPU thread (Core i9-13900HX, CPython 3.13.7). The inputs are Python lists of four IDs. Encoding includes validation, ranking and any sorting. Decoding returns lists of increasing tuples. The measurements exclude loading, converting the input arrays, checking layouts and writing files.

#grid((1.45fr,1.35fr,0.85fr,0.9fr,0.9fr),[Format],[Order kept],[Bytes],[Encode],[Decode],
[20 bits per set],[Token],[5,120],[4.85],[4.75],
[Base-$K$ sequence],[Token],[4,935],[7.96],[16.58],
[Ranked groups],[128-token groups],[3,504],[18.50],[268.00],
[Elias–Fano groups],[128-token groups],[3,648],[4.89],[4.07],
[Ranked histogram],[None],[2,489],[887.93],[2,544.74],
[Elias–Fano histogram],[None],[2,615],[5.34],[6.34])

The smaller histogram requires operations on large integers in this implementation. These single-pass observations in a fixed order characterize the reference code only. Four one-byte IDs use 8,192 bytes. Four six-bit IDs use 6,144 and can retain the ID order. Neither comparison includes scores, framing, integrity checks, resident memory or the cost of collecting IDs.

*Comparing counts in bytes.* There are 2,016 possible pairs and 41,664 triples. Each counter ranges from 0 to 2,048 inclusive. The third column uses twelve bits per counter. For the last column, encode any nonnegative table with $d$ bins and total $m$ by ranking its multiset among $binom(d+m-1,m)$ possibilities. This is a size calculation, ignoring route consistency.
#grid((1.5fr,1fr,1fr,1.1fr),[Counts],[32-bit],[12-bit],[Fixed total],
[Pairs ($m=12288$)],[8,064],[3,024],[1,048],
[Triples ($m=8192$)],[166,656],[62,496],[4,016])

These are format costs, not minima for realizable summaries. For example, a route histogram also answers triple queries. The 3,024-byte dense pair budget holds the exact ranked route histogram through 2,576 tokens. The next token exceeds it since $H(2576) <= 256^3024 < H(2577)$ and $H$ increases. For longer logs the chosen counter width must still accommodate every possible count. A sparse list with a 16-bit triple index and a 12-bit count would use 17,360 to 18,316 bytes here, given 4,960 to 5,233 nonzero triples and a known list length.

*Why order matters.* All six formats reproduced the labelled tables and calibration scores of all 228 recorded rows, including the 84 in Section 9. As a negative control, we treated a decoded histogram in colex order as chronological. The visit total on the first 128 tokens changed in 83 of 84 rows and the vector of eight 256-token batch peaks changed in all 84. Among the same eight pair-generated candidates the winning partition changed in 12 of 12 fits at prefix 128, ten at 512 and none at 2,048. Both grouped formats preserved all these quantities. We compare partitions up to device renaming. The eight peaks here use calibration tokens, separate from the later tokens in Appendix I. The examples concern calibration data with repeated layouts. They give no evidence of faster distributed inference.

#pagebreak()
#heading(numbering:none)[Appendix K. A sharp cost for independent reads]
Can a planner recover any one of sixteen 128-token blocks without decoding its neighbors? The catch is rounding. Giving each block 309 whole bytes costs 4,944 bytes. Combining all blocks as a single integer takes just 4,935 bytes. We determine exactly how many bytes one must read to reach that smaller size.

#note[*Fixed-address theorem.* Consider all 2,048-token sequences from Appendix J. The encoder outputs a fixed number of bytes. Each block reader has fixed addresses independent of their contents and no other information about the input. If a reader may inspect at most 309 bytes, the minimum frame size is *4,936 bytes*. With 310 bytes it is *4,935*. Both minima admit a single contiguous read per block. The lower bounds allow scattered reads.]

The decoder knows the block number and the code. It must recover token order and the set of four experts at each position. Layouts are irrelevant to this requirement. One may read a byte shared with another window. We charge that byte to both readers' budgets but only once to storage. This model excludes adaptive addresses, free input-dependent metadata, distributional assumptions and errors.

*Why one byte is unavoidable at 309.* Each block can take $A=K^128$ values, independently. For any set $T$ of readers with address sets $S_i$, fix all other inputs. Two assignments to the blocks in $T$ must differ somewhere in the union of the addresses they read. Thus
$ A^(abs(T)) <= 256^(abs(union_(i in T) S_i)). $
For one, two and three blocks, the required numbers of distinct bytes are 309, 617 and 926. These are integer comparisons, for example $256^925 < A^3 <= 256^926$.

Each reader therefore uses exactly 309 addresses. Two readers can share at most one byte. If a reader shares two distinct bytes with two different readers, the three together use at most $3 dot 309 - 2 = 925$ addresses. The same contradiction arises if one address belongs to three readers. Each block can therefore share at most one byte and only with one neighbor. Counting each private byte in full and each shared byte by halves gives at least $16(308+1/2)=4936$ bytes.

*Reaching 4,936.* Write each ordered block as a base-$K$ integer, first token least significant. Each integer needs 2,468 bits. Place two such integers $x,y$ into 617 little-endian bytes as $z=x+2^2468 y$. The first 309 bytes give $x$ after masking four high bits. The last 309 give $y$ after dropping four low bits. Concatenating eight pairs gives #raw("tight128"). This saves eight bytes over separate byte alignment. Any budget below 309 fails even for one block.

*The cost of isolating groups.* At 4,935 bytes the readers must form a connected graph when edges denote shared addresses. Indeed, for each $1 <= j <= 15$ let $m(j)$ be the least integer with $A^j <= 256^(m(j))$. Direct integer comparison gives $m(j)+m(16-j)=4936$ for every split. If the two groups had disjoint addresses, applying the projection bound to each group would require at least 4,936 bytes. The one extra byte in #raw("tight128") lets the reader pairs stay separate. This argument concerns access sets. It makes no assertion about corruption spreading through a connected component.

#pagebreak()
#heading(numbering:none)[K.1. Reaching 4,935 with a 310-byte window]
A window can use slightly more than one byte of its space to carry information for adjacent blocks. We adapt the spill technique of Dodis, Pătraşcu and Thorup to integer byte widths. The size cannot fall below 4,935 by the full sequence count in Appendix J.

*Construction.* Use 16 consecutive windows of width 310, starting at byte zero. The overlap between windows $i$ and $i+1$ is $w_i$ bytes. With dummy end fields $w_0=w_(16)=0$, the list $w_1,dots,w_15$ is
$ (3,1,2,1,2,1,2,1,2,1,2,1,2,1,3). $
The total is 25, leaving $16 dot 310-25=4935$ distinct bytes. Window $i$ has $d_i=310-w_(i-1)-w_i$ private bytes. The first left radix is $L_1=1$. Recursively set
$ R_i = ceil(A/(256^(d_i) L_i)), quad L_(i+1) = floor(256^(w_i)/R_i). $
The table gives both radices. Block numbers start at one.
#block[
#set text(size:9.6pt)
#grid((0.72fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr,1fr),[$i$],[1],[2],[3],[4],[5],[6],[7],[8],
[$L_i$],[1],[5839],[2],[45],[4],[91],[8],[182],
[$R_i$],[2873],[126],[1437],[64],[719],[32],[360],[16],
[$i$],[9],[10],[11],[12],[13],[14],[15],[16],
[$L_i$],[16],[364],[32],[728],[64],[1456],[128],[2919],
[$R_i$],[180],[8],[90],[4],[45],[2],[5746],[1])
]
For $0 <= x_i < A$, use successive division to write
$ x_i = c_i + 256^(d_i) (ell_i+L_i r_i), quad 0 <= c_i < 256^(d_i), quad 0 <= ell_i < L_i. $
Then $0 <= r_i < R_i$. Write $c_i$ privately and store $r_i+R_i ell_(i+1)$ in the shared field to the right. The word fits since $R_i L_(i+1) <= 256^(w_i)$. Its remainder modulo $R_i$ belongs to the left block and the quotient belongs to the right. This recovers all digits from the specified window alone. The two exterior digits vanish since $L_1=R_(16)=1$. This is #raw("joint128").

*Scope.* The extra byte of reading saves one byte per frame. Tight packing is simpler. Updating a shared word requires preserving its other digit. A valid change to that word can alter both blocks undetected. Neither format provides integrity protection or promises a single physical I/O.

#block(fill:rgb("#f1f6f5"), inset:7pt, width:100%)[#set text(size:9.8pt)
*Prior work.* See #link("https://people.csail.mit.edu/mip/papers/succinct/succinct.pdf")[Pătraşcu, _Succincter_], #link("https://people.csail.mit.edu/mip/papers/trits/paper.pdf")[Dodis, Pătraşcu and Thorup, _An Alternative to Arithmetic Coding with Local Decodability_, Lemma 3] and #link("https://www.cs.princeton.edu/~hy2/files/succinct_dict.pdf")[Yu, _Nearly Optimal Static Las Vegas Succinct Dictionary_, Definition 4.15]. The specific contribution here is a finite byte schedule with matching lower bounds for this access model.
]

#pagebreak()
#heading(numbering:none)[Appendix L. Scoring a compressed trace]
Suppose a planner will evaluate several layouts on the same log. Reconstructing the ID lists for every candidate would exaggerate the benefit of operating on ranks. We compare four ways of answering the same question from the same 3,648 bytes. The input is #raw("ef128"), the grouped Elias–Fano format from Appendix J. Its payload is 28.75% smaller than #raw("pair20"), which preserves token order.

*What survives.* Each 228-byte block gives 128 sorted colex ranks, including repetitions. For a layout $L$ let $D(L,r)$ be the number of distinct devices among the four experts of rank $r$. If $p_i$ is the position of the $i$th set bit counted from zero, and $u_i$ is the stored 12-bit low part, the exact block cost is
$ sum_(i=0)^127 D(L,u_i + 4096 (p_i-i)). $
Indeed, the second argument is the original rank at sorted position $i$. Summing a function over a permutation preserves the sum. One may tabulate the costs for $L$ in colex order once and accumulate the entries as the ranks arrive. This still decodes Elias–Fano. It skips the per-token conversion from rank to expert IDs.

#grid((1fr,2.25fr,1.08fr,1fr),[Method],[What a rank supplies],[Table bytes],[Per frame],
[Binary],[IDs by inverse binomial search],[1,280],[8,192],
[ID book],[Four IDs from a shared array],[2,541,504],[8,192],
[Masks],[64-bit expert incidence mask],[5,083,008],[16,384],
[Dense],[One cost byte for this layout],[635,376],[8,192])
The final column counts a reusable array of IDs, masks or 32-bit ranks in the native implementation. A streaming single-layout scan needs none of those arrays. Binary uses the compiled binomial constants. The two shared arrays survive layout changes. Masks count nonempty intersections with four 64-bit device sets. Dense rebuilds a cost table for each new layout. Keeping eight costs per rank takes 5,083,008 bytes. These counts exclude allocation overhead, scratch space, inputs and output.

*Checks and a failure.* On twelve logs from [4], the two ordered formats returned the original set at every position in 384 shuffled block reads. All four native methods agreed with direct set counting on all $228 times 16 = 3648$ layout-block comparisons. The 228 recorded rows can repeat layouts. If we ask for the first token alone, sorting within the first block changed the set on all twelve logs and the cost on 106 of the 228 rows. For example, swapping a token confined to one device with a token touching all four leaves the same compressed block but changes that prefix cost by three.

#block(fill:rgb("#f1f6f5"), inset:7pt, width:100%)[#set text(size:9.8pt)
*Context.* Querying encoded values is standard. See #link("https://web.stanford.edu/class/cs245/spr2019/readings/c-store-compression.pdf")[Abadi, Madden and Ferreira, _Integrating Compression and Execution in Column-Oriented Database Systems_]. For a different use of local Elias–Fano lists see #link("https://pages.di.unipi.it/rossano/assets/pdf/papers/SIGIR14.pdf")[Ottaviano and Venturini, _Partitioned Elias–Fano Indexes_].
]

#pagebreak()
#heading(numbering:none)[L.1. When does the table pay for itself?]
We repeated the comparison on one CPU thread with the same twelve calibration logs. Each native job starts with compressed bytes unless marked resident. The eight alternatives are the first eight distinct partitions in the recorded layouts, ignoring device names. This experiment times evaluation of given layouts. It does not evaluate their statistical quality.

#grid((2.05fr,1fr,1fr,1fr,1fr),[Job, in µs],[Binary],[ID book],[Masks],[Dense],
[Build table only],[—],[1063],[2652],[802.5],
[First one, with builds],[280.6],[1094],[2674],[844.8],
[First eight, with builds],[300.2],[1112],[2696],[6572],
[New layout],[280.3],[36.54],[38.34],[842.8],
[Eight new layouts],[298.2],[60.95],[65.95],[6530],
[Resident, eight new],[25.45],[25.08],[27.70],[6534],
[Resident, prepared],[3.21],[3.19],[3.31],[1.31],
[12 frames, per frame],[276.6],[35.26],[36.81],[99.45],
[192 frames, per frame],[276.1],[33.61],[35.29],[35.47],
[768 frames, per frame],[276.6],[33.51],[35.06],[32.46])

The two first-use rows include filling the shared dictionaries. All other queries may reuse those dictionaries. Dense pays to build each new layout's table. Multi-layout jobs decode a frame just once. The last three rows apply a single new layout to a cyclic stream of the twelve frames, paying setup once per stream. They test reuse on the same small working set. Resident queries start from the relevant array. With both array and layout ready we isolate accumulation. In practice an unchanged answer can itself be cached.

*Decision.* For one fresh frame, binary search avoided the construction cost. With a shared ID book, decoding once was effective when changing layouts. Dense beat the ID book in only one of nine rounds at 192 frames and eight of nine at 768. The ranges overlap at 768. There is no portable crossover estimate here.

*Python comparison.* At fixed layout, processing one frame from bytes took 1.43 ms with the table prepared, against 4.34 ms for the original decoder followed by scoring. Filling the table took 80.67 ms. With the ranks or IDs already in lists the respective times fell to 153.4 and 340.3 µs. An in-memory 128-token read took 243.0, 245.6 and 274.6 µs for tight packing, shared windows and paired 20-bit IDs. Grouped Elias–Fano took 253.9 µs and returned sorted sets.

*Protocol.* Medians of nine native and seven Python round means, after warm-up, with shuffled method order. Windows x64, Core i9-13900HX, MSVC 19.41 with optimization and CPython 3.13.7. Native buffers were preallocated. Archive I/O, candidate generation, process startup and model execution are excluded. The accompanying timing files report every round. These are local costs on a single machine. They do not measure distributed speed.
