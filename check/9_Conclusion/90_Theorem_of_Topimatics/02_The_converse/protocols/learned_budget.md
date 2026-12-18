# Protocol: the budget of a piece, learned or blind

Protocol of 20 November 2026, written **before any launch**. The results will be added at the end of the file, without touching what precedes.

## 1. The question

Producing the piece of a mandate costs all the more as the mandate is high and thin: the producer doubles the number of subdivisions of each contour, starting from one, until the recomputation by the receiver isolates the count. Neighbouring slices require neighbouring budgets. Can a memory of the mandates already served choose the starting budget, and cost less than a blind doubling, **training included**?

It is the only place where a memory has something to gain on ζ: the cost grows fast, and the verification does not depend on the way the budget was chosen. The Lean reader accepts or refuses a piece on its content alone.

## 2. The ceiling, computed before any measurement

An attempt at n subdivisions costs 64·n panels per contour. Blind doubling up to the sufficient budget n spends 64·(1 + 2 + … + n) = 64·(2n − 1) panels. A perfect choice spends 64·n.

- **The maximal saving is therefore a little less than half** of the panels, contour by contour.
- **Aiming one notch too high costs double** what is needed; aiming too low forces doubling afterwards, and one falls back on the blind cost from that point.

As on field A, the grid is geometric: a learned rule can win only if it rarely errs upwards. The exact ceiling of the panel will be computed before the launch, from the reference pass, and published in this file.

## 3. The mandates

- **Training**: the bands found by the series of ranks 1 to 30, with their cuts. One mandate per band.
- **Test**: the bands of ranks 31 to 60, disjoint from the first.
- All below height 150, where the producer concludes with its current settings; a band above is recorded separately.
- Half-width 1/8, scale 2⁴⁸, degree 120: the settings of the public producer, unchanged throughout the measurement.
- A second test panel, drawn by an external third party after the deposit of this protocol, if a third party is designated.

## 4. The arms

Each arm chooses, for each contour of the mandate, the number of subdivisions with which to begin; then the producer doubles from there until isolation, as usual.

| Arm | Rule | Requires the engine? |
|---|---|---|
| A. Blind doubling | start at 1 | no |
| B. Constant | start at the median budget of the training mandates | no |
| C. Raw precedent | start at the budget of the training mandate nearest in height and in slice width | no |
| D. Memory of the engine | Alicia receives the training episodes (mandate, sufficient budget, cost) and proposes the starting budget | yes |
| E. Permuted memory | as D, with the budgets of the training episodes permuted between mandates | yes |
| F. Perfect choice | the sufficient budget, known afterwards from arm A | no (reference) |

Arm D is the level of the practice; the others are redone with the public programs alone. Arm F is not a rule: it gives the ceiling.

## 5. What is recorded

For each mandate and each arm: the proposed budget, written **before** the first attempt; the budgets tried; the sufficient budget; the panels computed; the duration; the piece produced and its fingerprint. For arms C, D and E: the cost of the training, in panels and in seconds, counted once.

Every piece produced goes through the public verifier and through the Lean reader. A piece refused by either is a failure of the arm that produced it, whatever its saving.

## 6. Criteria, fixed in advance

- **The unit is the panel computed**, training included. Time is given second.
- **Memory wins** if the cumulation of arm D is strictly below those of arms A, B and C on the test panel, training included, and if arm E stays above arm D.
- **A simple rule suffices** if arm B or arm C does as well as arm D. It will have to be written as such.
- **Memory is not specific** if arm E does as well as arm D.
- **The measurement is void** if a single accepted piece differs in counts from one arm to another: the counts do not depend on the budget, and a discrepancy would signal an error.

## 7. Prediction

I predict, without having measured it: the counts are identical in all arms; arm C (raw precedent) does at least as well as arm D, as in the four previous benches; the saving of the best arm over arm A stays below 40% of the panels, training not included. If arm D beats arms B and C, this will be the first bench where the memory of the engine does better than a simple rule.

## 8. What will be published

This protocol and its fingerprint; the mandates; for each arm the record of § 5; the ceiling of § 2; the pieces, verifiable by the public producer and the Lean reader; an extract in `paper/engine/`. Everything is published, whatever the result.

## 9. What the measurement does not show

It bears on mandates below height 150 and on simple zeros. It says nothing about coverage: a well-chosen budget returns a piece faster, it does not make certifiable a mandate that is not.

---

## Results (replayed under the common rule of the pieces)

Fingerprint of the protocol before launch: `a70690ab4a315add403498834e13f4178dd0bf86337a8a51676bebc890edf2dc`. Public producer `generic_piece.py`. Outputs: [`../05_Search_by_zero_number/results/learned_budget/`](../05_Search_by_zero_number/results/learned_budget/), rewritten by `learned_budget.py` (step `learned_budget` of the long check).

**Deviation from the protocol, stated before the figures.** After removal of duplicates and of bands above height 150, the training has 20 mandates (bands from 8 to 104) and the test 11 (bands from 104 to 148), instead of the 30 and 30 planned. Each mandate has two contours: up to the middle of the band, then up to the top. The test is therefore higher than the training: the learned rules extrapolate there. The second panel, drawn by a third party, was not done.

**A defect corrected during the measurement.** The first launch stopped: the public verifier recomputed each piece starting from one subdivision, and therefore refused a correct piece produced from another budget. It now recomputes each table at the number of subdivisions it declares, like the Lean reader.

**The common rule of the pieces.** The first measurement (20 November) came before the common rule of the pieces (boxes widened by 2 % + 2^-40, and the kernel's test passed before a piece is emitted). Replayed under that rule, four cuts need one more doubling: the cut at 94 of the training mandate 92–94 (2 to 4 subdivisions), the first cuts of the test mandates 108–112 and 112–116 (1 to 2) and that of 128–132 (2 to 4). Acceptances and counts are unchanged.

| Arm | Panels computed, test | Gap to the blind arm | Pieces accepted |
|---|---:|---:|---:|
| A. Blind doubling | 17,104 | — | 11 / 11 |
| B. Median of the training (4 subdivisions) | 14,848 | − 13.2% | 11 / 11 |
| C. Raw precedent | 11,648 | − 31.9% | 11 / 11 |
| F. Perfect choice | 9,280 | − 45.7% | 11 / 11 |

Training, common to the learned arms, counted once: 27,703 panels. The counts are identical in all arms.

Arms D and E read an answer of the engine, which is not deposited (D7); their results are not replayed here.

**What the replayed arms establish.** A rule of neighbourhood without the engine, the raw precedent, saves 5,456 panels over blind doubling, i.e. 70% of the ceiling (the perfect choice saves 7,824, i.e. 45.7%), and the counts do not depend on the budget chosen. The training is not paid back on a single panel: its cost, 27,703 panels, is about five times the saving.
