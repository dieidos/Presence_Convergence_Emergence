# Protocol: practised coverage, rank by rank

Protocol of 20 November 2026, written **before the launch**. The results are added at the end of the file, without touching what precedes. The core of the engine is not touched: the measurement uses only the public producer `generic_piece.py`.

## 1. The question

Coverage, an accepted receipt for each occurrence, is the practised part of RH: no measurement proves it. One can nevertheless record how the producer practises it, occurrence after occurrence, with three invariants:
- λ, the contraction rate of the refinement;
- T_ε, the number of refinements before acceptance;
- δ*, the residual defect.
Where does the producer struggle, as the rank rises?

## 2. The imposed request

Ranks 1 to 100 (up to height 237 or so), fixed here before the launch. No third party is designated: the sequence is imposed by this protocol, not chosen in view of the results.

## 3. The procedure

- **Tiling.** The heights from 10 to 238 are tiled into mandates of height 2, of half-width 1/8. Each mandate is counted by the producer, from the primes, without a table of zeros.
- **Separation.** A mandate of count 2 or more receives cuts at the quarters, then at the eighths, until each slice counts at most 1. A cut that does not conclude at budget 128 is moved by 1/16; the move is recorded.
- **The rank.** The counts add up from 10: the circulation of counts gives each slice of count 1 its rank.
- **The degree, free.** For each mandate, the degree of the jet and the cut-off in primes are chosen before any computation, the smallest whose truncation error, bounded by Euler–Maclaurin of order 16, stays below 0.05. The measurement of 20 November (`cout_majorant`) shows that a piece tolerates an error of 0.3.
- **Scale** 2⁴⁸ at emission.

## 4. What is recorded, per accepted contour

- the subdivisions tried and the **spread** of the sum recomputed by the receiver at each attempt;
- **T_ε**, the number of doublings until isolation;
- **λ**, the ratio of the spreads of two successive attempts, then its geometric mean;
- **δ***, the residual spread, extrapolated by Aitken on the last three spreads; for this, one more doubling is computed after acceptance;
- the **minimal scale** 2^k that still isolates: the boxes at 2⁴⁸ are rounded outwards to 2^k, for decreasing k;
- the **panels** and the time;
- the **margin of |f|** on the contour, read on the boxes;
- the **distance from the contour to the nearest zero** (the margin η). It is computed **a posteriori** with mpmath (`zetazero`), outside the certified computation, for reading only.

## 5. Predictions, before measurement

1. The hundred ranks are all isolated: no multiple zero and no pair off the line are expected below 237.
2. λ stays close to 1/2, the contraction in 1/N, at every height.
3. T_ε and the panels grow mainly when a zero grazes a cut (small η), and little with the height.
4. The minimal scale stays far below 2⁴⁸, except for the contours with small η.
5. The degree needed grows slowly, from 90 to 140.
6. Where the producer struggles, it is the distance to the zero, not the height.

## 6. What is published

This protocol and its fingerprint, the complete record, and a dated extract in `paper/engine/`, without code, as it comes out. A prediction proved wrong is published as such.

## 7. What the measurement does not show

Nothing beyond height 237, and nothing of coverage itself: it is a map of the effort, not a proof. The distance to the zero is read with an external table, to understand the effort, never to certify.
