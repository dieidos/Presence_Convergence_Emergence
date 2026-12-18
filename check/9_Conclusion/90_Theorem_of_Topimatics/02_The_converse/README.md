# Receiving the occurrence designated by another Hand

The requester gives an open rational disk $D$, with its identifier. It designates the possible unique occurrence in it. The prover starts from the disk alone, without memory, table of zeros or supplied certificate. Counting zeros with multiplicity makes it possible to check the designation itself. All the conclusions below concern regions of the upper half-plane, with no pole on their closure.

## The algebra of the answer

### Alicia when several occurrences share a height

In the diagram, T13 forms the moments of the cell, T14 tests the separation on the same indices and T15 draws from it the receipt for the requested copy. AF passes the local result to T16. For a stable and exhaustive double cell at a common height, the exact value \(\zeta(1/2+it)=0\) brings back the collective class. The two indices are fixed, so the two points coincide. Lean deduces order two from this. The proof that the derivative vanishes and the answer concerning the requested copy follow by *jet_and_receipt_of_order*. [Diagram](../../../../paper/figures/en/fig04.png) · [Midpoint theorem and order of the fibre](../../../../proof/Proof/9_Conclusion/008_Topimatics.lean)

In a cell that also contains other points at the same height, the order at a designated point \(z\) can be controlled by means of the moments of the cell. For each occurrence, \(h_i=\rho_i-z\) is real. For every real \(a\), the weight \((1-ah_i^2)^2\) equals one at \(z\) and is nonnegative at every other point. The trace

\[
U_a=\sum_i(1-ah_i^2)^2=p_0-2ap_2+a^2p_4
\]

therefore bounds the order at \(z\) from above as soon as the cell contains all its copies. Here the \(p_j\) are the moments in the horizontal coordinate \(\rho-z\). An independent lower bound \(q\) for the order and a certified upper bound \(U_a<q+1\) give the exact order by integrality. The upper bound is the theorem *order_le_quartic_trace*. The common height is a hypothesis to be certified. An ordinary bracketing of nearby heights does not supply it.

The reproducible test concerns the auxiliary function \(H(s)=\zeta(s)^2\zeta(s-b)\zeta(s+b)\). The two disk counts from the Euler product isolate the same simple zero of ζ. The real translations place the two neighbours of \(H\) at the same height as this zero. The factorisation imposes two central copies. The quartic trace equals exactly \(5/2\), so their number is two, while the count of the whole disk equals four. Here the copy of index 1 exists and index 2 is absent. The moments of \(H\) are deduced from the exact displacements and from the receipt of the factors. The computation tests a mixed cell of a function built from ζ. [Program](06_Relay_and_moments/quartic_trace.py) · [Receipt and computation on the primes](06_Relay_and_moments/results/quartic_trace.json)

### A request given by the zero number alone

The Hand asks for zero number 47 without giving any height, disk or sign. The horizontal prover can also receive another positive zero number. The gamma term of the counting formula suggests a starting height. For each horizontal tried, it builds the continuous argument of ζ between \(2+iT\) and \(1/2+iT\). At abscissa 2, \(\sum_{n\ge2}n^{-2}<1\) ensures the continuous choice of the principal argument from \(t=0\). Each horizontal portion has an image enclosed in a complex rectangle that excludes zero. The change of argument between its endpoints therefore lies strictly between \(-\pi\) and \(\pi\). The functional symmetry also excludes a zero on the other half of this horizontal. The exact formula \(N(T)=1+(\theta(T)+\arg\zeta(1/2+iT))/\pi\) then gives an absolute count with multiplicity. The values of ζ come from the jet of the Euler product, from the upper bound of its tail and from an Euler–Maclaurin bound for the continuation. The value of \(\theta\) uses the continuous determination of \(\log\Gamma\). [Counting formula and branch convention](https://flintlib.org/doc/algorithms/special-functions/zeta-zeros.html) · [Evaluation of the logarithm of gamma](https://flintlib.org/doc/acb_hypgeom/gamma.html)

From this folder, the following command redoes the search from the zero number alone.

~~~powershell
python -B _library/horizontal_count_by_euler.py --rank 47
~~~

The three counts at heights 138, 139 and 140 equal 46, 47 and 48 respectively. They place the imposed zero number in the block of two and the neighbour in the upper singleton. Once this singleton is checked, the mirror fixes the remaining occurrence in the block. The search may stop undecided if its certified horizontals do not supply the three required counts. In particular it does not separate two occurrences at the same height by a horizontal cut. [Verification rectangle prior to the search](01_Zero_47/data/request_zero_47.json) · [Receipt of the producer from the zero number alone](01_Zero_47/results/horizontal_search_47.json) · [Recomputation at the boundaries of the block supplied by the other route](01_Zero_47/results/horizontal_check_47.json)

The [inventory of computations already acquired](06_Relay_and_moments/arithmetic_inventory.md) gathers the cuts, disks, moments, pivots, blocks of three and sums of prime powers. It states for each case what was recomputed and what comes from an earlier receipt. The [search programme by multiplicity](06_Relay_and_moments/producing_the_occurrence_certificate.md) details the case where a mere count of sign changes leaves occurrences to be identified.

Let $M(s)=1-\overline s$ be the mirror of ζ. If $D$ contains the unique occurrence $i$, the reflected disk contains the unique occurrence $Mi$. The occurrences contained in the **lens** $D\cap M(D)$ therefore form exactly the intersection of two singletons. The identity follows

\[
 \#\bigl(D\cap M(D)\bigr)=\mathbf 1_{M i=i}.
\]

It gives two possible arithmetic answers. A count equal to one certifies that the mirror fixes the requested occurrence $i$. A count of zero certifies that the mirror moves $i$. If fixity is acquired and if $F$ was already blessed, the block to pass on is $F\cup\{i\}$. A receipt in which $D$ has count zero establishes that the request designates no occurrence. A count greater than one keeps open the question of which one is requested. [Union and answer criterion](../../../../proof/Proof/8_AF/AF_01_UniversalClosure.lean)

A second way of certifying fixity consists in building a mirror-stable region $E$ containing $D$. If $E$ also has count one, $i$ and $Mi$ must be the same element of it. The prover builds a disk centred on the critical line at the requested height. Its radius is the smallest power of two that covers the input disk at that height. The lens computation can work directly on $D$ and its image, independently of the choice of an envelope.

## What was produced cold

| Request and origin | Answer on ζ |
|---|---|
| Off-centre disk at height $2533/25$, taken from the tests of the search by zero number | The disk and the envelope each have count one. The lens also has count one. [Receipt](05_Search_by_zero_number/results/disk_2533_25.json) |
| Off-centre disk at $337/16$, imposed before the computation | Same triple count. The second Hand can receive the occurrence from this designation alone. [Receipt](05_Search_by_zero_number/results/request_337_16.json) |
| Centred disk at $113/8$, imposed before the computation | Count one on the disk, which is already its own mirror. [Receipt](05_Search_by_zero_number/results/request_113_8.json) |
| Control disk at height 20 | Count zero. [Receipt](05_Search_by_zero_number/results/control_height_20.json) |
| Wide disk at height 18 | The prover abstains. An independent check by isolating each zero number establishes that the disk contains two occurrences, and its envelope three. [Receipt](05_Search_by_zero_number/results/wide_designation_control.json) |

The disk and envelope computations were reproduced twice, then those of the lens twice. An independent check of the zero numbers by FLINT finds the occurrences 30, 2 and 1 respectively for the three positive requests. These zero numbers were obtained after the decisions. [Lens counts: five recorded calls `lens_*`](06_Relay_and_moments/replay_inventory/) · [Independent computation by zero number](05_Search_by_zero_number/zero_check.py) · [Control counts: recorded call and its output](06_Relay_and_moments/replay_inventory/zero_check.json)

The algebraic junction is written in Alicia's active file. `singleton_mirror_lens` expresses fixity by the intersection and the cardinal of the union. `respond_to_counted_enclosure` gives the blessed extension and the equality of the energy on the former coefficients. The contour counts are the arithmetic inputs of this junction. [Lean source](../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_11_Blessing.lean)

## When sign changes leave occurrences to be identified

The requester may designate **the second zero of a cell by height**, or **the second copy of the same zero**. These are two different verification rectangles. In Lean, an occurrence of ζ is a pair \((z,k)\) where \(0\le k<\mathrm{ord}_z\zeta\). A proof that the point is fixed holds for each copy that exists. To add precisely \((z,k)\) to the block already blessed, the recipient checks that this copy belongs to the fibre and keeps its index in the union. [Definition of the index](../../../../proof/Proof/1_Framework/T01_02_ZetaSpectrum.lean) · [Return on the fibre](../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean) · [Extension by union](../../../../proof/Proof/8_AF/AF_01_UniversalClosure.lean)

**A request resolved on ζ.** Take the stable cell of heights 14 to 22 and the partition that reads only its two endpoints. The two certified signs of ξ there are positive. The contour counts two occurrences. In the centred ordinate coordinate, their moments \(p_1,p_2\) give \(\Delta=2p_2-p_1^2\). The computation by the Euler product certifies \(\Delta>0\). The two roots are therefore real and simple. The formulas \((p_1-\sqrt{\Delta})/2\) and \((p_1+\sqrt{\Delta})/2\), brought back to the initial height, deliver here two disjoint intervals. The requester obtains the first or the second occurrence according to its local zero number. The third zero number is absent. The FLINT check found the two zeros in their intervals after the decision. The new computation reuses the cell and the moment prover already tested; the junction to the zero number is explicit. [Producer](06_Relay_and_moments/zero_by_moments.py) · [Three requests and receipts](06_Relay_and_moments/results/zero_numbers_by_moments.json)

The same prover now accepts the requester's rectangle. To test this change, we chose the cell of heights 20 to 26, with the same half-width, and asked for its second local zero number. The signs at the endpoints are both negative. The contour counts two and the discriminant is strictly positive. The Hand receives the requested zero number. FLINT then finds in the transmitted interval the zero of absolute index 3. This outside index served only for the check after the decision. Replay from that folder with `python -B zero_by_moments.py 2 --cell 20 26 1/8`. [Receipt of the new cell](05_Search_by_zero_number/results/local_zero_2_cell_20_26.json)

**If the point has several copies.** In a stable cell of count two, a proof of \(\Delta=0\) establishes a double real root. An interval that allows both a positive and a negative discriminant leaves the question open. A proof of \(\Delta\ge0\) suffices to bless the two occurrences of the block; to receive a second copy **at the same point**, one must establish that this copy exists. On the exact polynomial \((X-1/2)^2\), successive divisions and derivatives certify order two. Alicia refuses the receipt of the first copy presented for the second. A new act for the second uses the same fibre proof and the next Hand recomputes it. The third copy is absent. On two points that the mirror exchanges, the engine records the obstruction. These checks test the attribution of the receipt to the right index on models. The present measurements on ζ concern simple roots.

**When the cell is larger.** If the Hand has a proved lower bound \(m\) for the order of the **requested point**, in a stable cell containing its whole fibre and of count \(c<2m\), the mirror fixes this point. Otherwise its fibre and the reflected fibre would be disjoint and would together contain at least \(2m\) occurrences. The exact vanishing of the derivatives of orders \(0,\ldots,m-1\) supplies such a bound. Lower counts in arbitrarily small disks centred on this same point supply another sufficient hypothesis. A finite number of nested disks or a derivative ball containing zero does not supply this hypothesis. At the scale of a block, an exact recurrence of moments whose polynomial annihilates the support, together with the required positivity, also makes it possible to bless the block by counting all its copies. [Majority, order and local disks](../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_04_Occurrences.lean) · [Recurrence and positivity of the moments](../../../../proof/Proof/6_The_C_cycle/61_Alicias_classes/T08_11_Blessing.lean)

The remainder "count minus sign changes" is even on a stable slice with regular boundary and endpoints of strict sign. It may come from two simple roots insufficiently separated by the partition, from a multiplicity on the line or from an exchanged pair. A local certificate suffices for the requested copy, even if the remainder of another part remains undecided. No new arithmetic constant enters these criteria. The Euler product controls its tail with the classical bound \(\vartheta(x)\le x\log 4\) and the law \(\psi(t)\le\theta_X t\); its resources are the primes, the nodes and the precision, with a dyadic refinement. The margin checks are made in balls. The zero number, the copy number, the count and the moments belong to the request and to its answer. [Even remainder and computation from the primes](06_Relay_and_moments/producing_the_occurrence_certificate.md)

## What comes from the primes

The sieve gives the primes used. Adding the logarithms of their factors gives each $\log n$. From these data, Euler–Maclaurin produces a ball for ζ on each whole arc. Writing $m$ for the order of the formula, $n$ for its cutoff and $\sigma=\Re s$, the remainder is bounded by

\[
 \frac{4\,|(s)_{2m}|}{(2\pi)^{2m}}\,
 \frac{n^{1-\sigma-2m}}{\sigma+2m-1}.
\]

This bound follows from the integral of the remainder and from the Fourier series of the periodic Bernoulli polynomial. The interval of $\sigma$ covers the whole arc. A constant or linear model is chosen once for the disk. If the difference with ζ is strictly smaller than the modulus of the model at every point of the boundary, Rouché's theorem gives the count of the model. For the lens, the check encloses the image of each arc in an open half-plane avoiding zero, sums the variations of argument between its endpoints and requires a unique integer count. The lens check shares the arithmetic evaluator with that of the disk. [Euler–Maclaurin for ζ](https://dlmf.nist.gov/25.2#iii) · [Fourier series of the Bernoulli polynomials](https://dlmf.nist.gov/24.8#E1)

## When the requester gives a zero number in a band

The [producer by zero number](_library/zero_in_band.py) also receives a band of rational heights and a relative zero number, without disk, without prior certificate and without table of zeros. The arithmetic contour gives the total number of occurrences in the band. On the critical line, the completed function ξ is real. Each sign change between two readings of strict sign designates at least one occurrence. As soon as the open disjoint intervals thus obtained are as numerous as the count of the contour, each contains exactly one simple occurrence and all the zero numbers of the band are located. The interval at the requested zero number gives the diameter of a stable disk that contains this single occurrence. [Producer on the bands, independent of the others](../../../7_The_E_cycle/72_Alicias_Hand/14_An_arithmetic_request_for_the_Hand/verify.py)

On the band from 120 to 128, the second occurrence is received and the fifth zero number is absent. On the band from 1 to 128, the first contour budget runs out. A follow-up with more nodes computes the 42 intervals and produces the disk of the thirtieth zero number. Each of the three positive geometric designations above can meet only one of these intervals in height. The corresponding relative zero numbers are therefore also certified by the primes. The FLINT witness separately supplies the check of the absolute zero numbers on these examples. [Second zero number: recorded call](06_Relay_and_moments/replay_inventory/zero_120_128_2.json) · [Absent zero number: recorded call](06_Relay_and_moments/replay_inventory/zero_120_128_5.json) · [First budget](05_Search_by_zero_number/results/zero_1_128_30.json) · [Follow-up and intervals](05_Search_by_zero_number/results/zero_1_128_30_resumed.json)

### When the requester gives the ordinal number alone

The [producer by absolute zero number](_library/absolute_zero.py) receives an integer counted from the first occurrence of positive height. It starts by proving, on a rectangle around the real axis, that the initial part is empty. For this computation, it applies the argument principle to the holomorphic function $(s-1)\zeta(s)$, which equals one at the removed pole. The vertical edges surround the whole critical strip. It then goes through the slices of dyadic heights, keeps their counts, then subtracts the prefix of the requested zero number. When the sign changes on the line exhaust the count of the requested slice, the interval at the residual zero number gives an isolating disk. An undecided contour interrupts the walk.

Giving the single integer 30 to the program yields the disk centred at $1/2+(405/4)i$ of radius $1/4$. The request, the intermediate counts and the geometry produced are kept in the output of the recorded call. A new Rouché computation on the returned disk finds a singleton again. The certification of the origin and the order of the slices establish the absolute zero number from the primes. [Recorded call at zero number 30 and its output](06_Relay_and_moments/replay_inventory/absolute_zero_30.json)

The single integer **37** was then imposed, after the trial of zero number 30. The program started again from zero. It passed on the count of the previous slices, found the residual zero number and built the disk centred at $1/2+(465/4)i$ of radius $1/4$. The direct computation on the boundary of this disk returned count one. The zero number belongs to the same finite segment already explored. A separate check of all the intervals of this segment by FLINT found the announced zero number for each. [Request 37 and answer from the origin: recorded call](06_Relay_and_moments/replay_inventory/absolute_zero_37.json) · [Direct replay of the disk](05_Search_by_zero_number/results/rouche_zero_37.json) · [Check of the zero numbers of the segment](05_Search_by_zero_number/results/absolute_zero_numbers_check.json)

**Successor test.** The first occurrence after this prefix was then requested. Zero number 43 was received at the initial budget. Its residual zero number equals one in the next slice. Exhausting the count by the sign changes gives its disk and FLINT finds in it the single zero of index 43. The Rouché test by constant or linear model remains undecided at the ceiling on this same disk. A local certificate by the prime powers was also produced. The circumscribed square contains a single zero. The opposite signs of ξ at the two ends of the chord impose a zero inside the disk. It is therefore the same one. [Computation from the zero number: recorded call](06_Relay_and_moments/replay_inventory/successor_43.json) · [Check of the disk and of the zero number](05_Search_by_zero_number/results/successor_43_check.json) · [Square and chord from the Euler product](06_Relay_and_moments/results/euler_successor_receipt.json)

**From the zero number to the second Hand.** In the engine, the two Hands each regenerated the disk of zero number 37 from the single integer and recomputed its count by Rouché. The transmitted act binds the zero number, the fingerprint of the count from the origin and the receipt of the disk. The sealed readings were reopened for the second reading. The second seal and the new computation were checked. On the geometric control requests, a change of identifier, of radius, of declared requester or of file content was refused before recomputation. This attests the faithfulness of the passage between the Hands. The identity of the occurrence comes from the arithmetic of the zero number and of the count.

## Use of the article's registry

The [interleaved search programme and its proofs](../04_Soundness/lean/FairSearch.lean) associates each visit with a task number and an integer budget. At the visit \(\operatorname{pair}(j,b)\), task \(j\) has \(b\) steps. If it then produces an act that the local check accepts, the programme finds it at that visit, even if the first task runs forever. This result assumes that each step and each individual check terminate. For Weil's schedule, covering the strict Negatives alone suffices for the equivalence between RH and the absence of a Negative issued on the infinite walk. For receiving occurrences, it remains to establish that every occurrence has an accepted finite local certificate. [Schedule of the requests](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_06_ClosedVerdict.lean) · [Closure by total reception](../../../../proof/Proof/8_AF/AF_04_ExternalClosure.lean)

$D$ is the quantified datum of the requester. $M(D)$, the lens, $E$ and $F\cup\{i\}$ are defined from the objects already present. The count, the fixity and the Rouché margins are results of the computation. The resources are the primes, the node budget of the contour, the working precision and the base of the dyadic refinement. The Euler–Maclaurin order and the subdivisions actually used are stated in the receipts or the code as choices of this implementation.

Arb propagates the error margins directly in balls. The radius of the envelope answers geometric inclusion alone. Tying it, as an optimal size, to a size law for windows, blocks and bands under a margin constraint would require another result. The lens criterion is formulated entirely by intersection, involution and counting.

## Replaying or imposing another request

Python and python-flint suffice. From this folder, the first call starts from the four fields of the [register of requests](_library/data/requests.json). The second accepts a new disk directly from the requester. The third counts the lens after certification of the singleton.

```console
python _library/verify.py request_337_16
python _library/verify.py my_request --disk 17/32 337/16 3/32
python _library/lens.py my_request --disk 17/32 337/16 3/32
python _library/zero_in_band.py 120 128 2
python _library/zero_in_band.py 1 128 30 --budget 65536
python _library/absolute_zero.py 37
```

The programs have a finite budget and may return an undecided answer. To pass from a relative zero number to the absolute zero number, the count below the band must be justified. In a band where the sign changes do not exhaust the count, the intervals found do not suffice to attribute all the zero numbers. A zero of even multiplicity may leave the sign unchanged. For blocks of several occurrences, the project also has criteria by moments, discriminant and pivots. Guaranteeing a disk of count one at each zero number would also establish the simplicity of all the zeros. Alicia's universal obligation is to receive every occurrence with its multiplicity. [Answer contract for ζ](../../../../proof/Proof/8_AF/AF_01_UniversalClosure.lean)

## Programs of the cell and of the search

All are run from this folder, with Python and python-flint: `generic_piece.py` is in `_library/`, `zero_series.py` in `05_Search_by_zero_number/`, and `neighbour_junction.py` in `../03_The_practice_accumulates/` (the example below gives the receipt path from this folder). None requires the engine.

| Program | What it does | Example |
|---|---|---|
| `generic_piece.py` | Produces or checks a piece for **any verification rectangle**: a rectangle of the critical strip and cuts in height. On each slice, it counts the zeros of (s − 1)ζ(s), of its derivative, of its square or of the derivative of its square (option `--function`). It stops when the recomputation of the Lean verifier isolates each count, and the check refuses five alterations. | `python _library/generic_piece.py emit my_piece.json 1/8 20 26 23 26` then `python _library/generic_piece.py verify my_piece.json` |
| `neighbour_junction.py` | Answers a neighbouring cell by inheriting the counts of a verified receipt. The returned receipt carries the **circulation of counts**: each integer, its origin (inherited or computed), its source, the differences and the total. | `python ../03_The_practice_accumulates/neighbour_junction.py ../03_The_practice_accumulates/cell_20_26/generic_piece.json b175f18ee8b8e53146ddd17c135a683dd212bf6cb05fa97de418580550918119 1/8 26 34 63/2 34` |
| `zero_series.py` | Runs the search from the zero number alone, for a list of zero numbers, and records the state, the number of attempts and the duration. | `python 05_Search_by_zero_number/zero_series.py FOLDER blessing 1 2 3` |
| measurement of the plays (not published) | Measures, on the verification rectangle 20–26, the Taylor remainder according to the height, the play of the enclosures and the widening they support. | — |
| practice through the library (not published) | Follows the cell 20–26 from Hand to Hand through the Risen Learning library, at https://risen-learning.com/. The archived prototype was reached through a service address of its own. For the public replay, sign in with Google or Microsoft through the [SDK](../../../7z_The_engine/README.md). The public arithmetic computes the counts. | — |

The pieces: `../03_The_practice_accumulates/cell_20_26/` (verification rectangle 20–26, archived and in the generic format), `cell_26_34/`, `cell_20_34/` (four cuts, counts 1 to 4), next to it, and `04_Order_and_copies/order/` (ζ and its derivative on 20–26; the check on a square between 14 and 15). The outputs of the measurements are under `../03_The_practice_accumulates/results/junction_20_26_to_26_34/`.

## Programs of the coverage and of the height

- `05_Search_by_zero_number/learned_budget.py`: the public arms of the measurement of the learnt budget. The protocol is `protocols/learned_budget.md`. Outputs: `05_Search_by_zero_number/results/learned_budget/`.
- the cost of the upper bound (not published): the error budget of the jet when the Euler–Maclaurin of order 16 is replaced by an order 2, 4 or 8.
- the tolerance of the jet (not published): the largest error of the jet that a piece tolerates.
- `03_Practised_coverage/practised_coverage.py`: zero numbers 1 to 101, with λ, T_ε, δ*, the minimal scale and precision of π, and the distance to the zero. The protocol is `protocols/practised_coverage.md`. Outputs: `03_Practised_coverage/practised_coverage/`.
- `generic_piece.py` can write `pi_low` and `pi_high` (option `--pi D`), a bracket of 1/(2π) that the piece carries and that the verifier checks. Without the option, the pieces are unchanged.
- `generic_piece.py` also accepts `--degree`, `--primes` and `--bits`; by default 120, 200 000 and 384. The verifier reads these settings again in the piece. Folder: `06_Relay_and_moments/undecided_then_certified/`.
- `../01_The_receipt_theorem/hundred_receipts.py`: an isolating piece of f and one of f′ for each of the zero numbers 1 to 100, for the Lean reader. Outputs: `../01_The_receipt_theorem/hundred/`.
- `03_Practised_coverage/circle_bound.py`: the closed bound of the large circle against the sampled maximum. Outputs: `03_Practised_coverage/results/circle_bound/`.
- `02_Verified_height_238/up_to_height.py`: the wide pieces (half-width 5/8) and the contiguous fine cells for "all the zeros up to T". Outputs: `02_Verified_height_238/up_to_238/`. `../01_The_receipt_theorem/binary_piece.py`: the conversion to the binary format of the Lean reader (`../01_The_receipt_theorem/hundred_binary/`). The prover admits half-widths up to 1.

**The replay of the two Hands at the same point.** This replay calls the engine, which is not published: its program stays in the internal folder. Its verifier is not published.

## Sealed engine acts

The acts sealed by the engine for zero number 47 and for the cell 20–26 are not published. Their SHA-256 fingerprints are: in [`01_Zero_47/trace.json`](01_Zero_47/trace.json) for zero number 47, and in [`cell_20_26/palindrome_receipt.json`](../03_The_practice_accumulates/cell_20_26/palindrome_receipt.json) for the cell 20–26. [`01_Zero_47/trace.json`](01_Zero_47/trace.json) is the journal of zero number 47, sealed by the engine and copied byte for byte. Its field names are not translated, since a translation would break the seal; [`01_Zero_47/GLOSSARY.md`](01_Zero_47/GLOSSARY.md) gives their meaning. [`verify_zero_47.py`](01_Zero_47/verify_zero_47.py) reads it as sealed: it recomputes the counts from the primes, checks the decisions and prints the fingerprints of the acts as attested.

**Names in the protocols.** The protocols in `protocols/` are published in English; the fingerprints they quote are those of the original French bytes (see [`protocols/README.md`](protocols/README.md)), and they use the names of their time: `search_from_rank.py` = `search_from_zero.py`, `rank_series_1_60` = `zero_series_1_60`; there, “zero number” means the number of a zero.
