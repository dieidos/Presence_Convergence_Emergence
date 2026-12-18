# Protocol of the junction: the receipt of 20–26 as a premise for the neighbouring cell 26–34

Protocol of 18 November 2026, written and deposited before any run. The results will be added at the end of the file, without altering what precedes. This is the conclusion test at the scale of a neighbouring mandate. Public producer only; no program of the engine.

## 1. The question

The third Hand receives a request it has not chosen: **are the occurrences of ζ between heights 26 and 34, in the band of half-width 1/8, fixed under the mirror?** It has at its disposal the receipt of the cell 20–26, which says: two occurrences between 20 and 26, one below 23.

Is the receipt a premise of its answer, and what happens if it is taken away from it?

## 2. The three arms

All at half-width 1/8, with the same producer (`generic_piece.py`, degree 120, cut 200,000, 384 bits).

**Arm R, with the receipt.** The Hand keeps the base of the receipt, height 20. It does not recompute the tables of 20–26. It does three things.

1. It checks the transmitted receipt: fingerprint of the file, then the integer sum of each of its two tables, which must isolate 1 and 2. It checks that the receipt has the same base (20), the same half-width (1/8) and that its top (26) is the bottom of the request.
2. It produces two new contours, from 20 to 63/2 and from 20 to 34.
3. It concludes by subtraction: the slice from 26 to 63/2 counts N(63/2) − N(26), the slice from 63/2 to 34 counts N(34) − N(63/2). A stable slice of count 1 has its occurrence fixed.

**Arm C1, without the receipt, same route.** The same two contours, from 20 to 63/2 and from 20 to 34, and nothing else. The Hand concludes what it can with these two counts alone.

**Arm C2, without the receipt, cold.** The autonomous piece of the mandate 26–34 cut at 63/2: two contours, from 26 to 63/2 and from 26 to 34.

## 3. Refusals to test in arm R

Each must be refused before any contour computation.

- Fingerprint of the receipt different from the one announced.
- Receipt of another half-width (the piece 20–26 at half-width 1/2).
- Receipt whose top is not the bottom of the request (the request moved to 27–34).
- Receipt one of whose counts has been modified (the sum of the tables no longer isolates it).

## 4. Deposited predictions

1. **Arm R.** N(63/2) = 3 and N(34) = 4 from base 20. With N(26) = 2 inherited: the slice from 26 to 63/2 counts 1, the slice from 63/2 to 34 counts 1. The two occurrences of the cell 26–34 are fixed and simple. The cell is blessed.
2. **Arm C1.** The same counts 3 and 4. The slice from 63/2 to 34 counts 1: its occurrence is fixed. Below 63/2, the count 3 is odd: at least one occurrence is fixed, without knowing which one nor how many lie above 26. **The cell 26–34 is not concluded.**
3. **Arm C2.** Counts 1 then 2. The cell 26–34 is blessed.
4. **Consistency.** The three arms agree on additivity: 2 + 2 = 4, and the lower slice of 26–34 counts 1 in R as in C2.
5. **Cost.** R and C2 each require two contours. **No cost gain** is predicted for R: its contours are higher than those of C2, hence at least as costly.
6. **Refusals.** All four are refused.

## 5. Criteria, fixed in advance

- **The receipt is a premise of the computation** if R concludes the cell 26–34 and if C1, with the same contours and without the receipt, does not conclude it.
- **The receipt is not necessary for the answer** if C2 concludes. In that case one must say exactly what the receipt brings: a route that avoids recomputing the already blessed cell and that returns a single block from 20 to 34, instead of two neighbouring blocks.
- **The receipt brings no cost gain** if the duration and the number of panels of R are greater than or equal to those of C2.
- The test fails if a predicted count is wrong, if additivity is violated, or if a planned refusal is accepted.

## 6. What this test does not measure

The receipt of 20–26 used is the public piece in the generic format, whose tables are identical integer for integer to the archived piece. The sealing of the act, its recall and the second seal require the engine and are not replayed. The request is imposed from within the project: it is not drawn by anyone external.

---

## Results (18 November, after deposit of the protocol)

Fingerprint of the protocol before the run: `2debe1f832ec06b2b68204562a8246224d28cb01e269506969beb0559f447a43`. Transmitted receipt: `cell_20_26/generic_piece.json`, fingerprint `2fbcf921…9a4e5d`. Program: `check/9_Conclusion/90_Theorem_of_Topimatics/03_The_practice_accumulates/neighbour_junction.py`. Python 3.13, python-flint 0.9.0. Outputs: `check/7_CycleE/imposed_occurrence/results/junction_20_26_to_26_34/`.

| Arm | Contours computed | Counts | Conclusion on the cell 26–34 | Panels | Duration |
|---|---|---|---|---:|---:|
| R, with the receipt | 20 to 63/2; 20 to 34 | 3 and 4; inherited: 1 at 23, 2 at 26 | slice 26 to 63/2: 1, fixed; slice 63/2 to 34: 1, fixed; **cell blessed** | 4,096 | 5.1 s |
| C1, without the receipt, same route | 20 to 63/2; 20 to 34 | 3 and 4 | slice 63/2 to 34: 1, fixed; below 63/2: count 3, at least one occurrence fixed; **cell not concluded** | 4,096 | 4.8 s |
| C2, without the receipt, cold | 26 to 63/2; 26 to 34 | 1 and 2 | two slices of count 1; **cell blessed** | 1,536 | 4.3 s |

The four planned refusals took place, each before any contour computation: different fingerprint; receipt from another band; top of the receipt different from the bottom of the request; receipt one of whose counts has been modified (“integer of the contour not isolated”).

**The six predictions are verified.** Counts 3 and 4; slices 1 and 1; C1 not concluded; C2 concluded; additivity 2 + 2 = 4; no cost gain for R; four refusals.

**Verdict according to the criteria of § 5.**

- **The receipt is a premise of the computation.** With the same contours, R concludes and C1 does not conclude. The difference rests on a single inherited integer, N(26) = 2.
- **The receipt is not necessary for the answer.** C2 concludes cold.
- **The receipt brings no cost gain.** R requires 4,096 panels and 5.1 s, C2 1,536 panels and 4.3 s.

**What the receipt brings, exactly.** It makes it possible to answer without touching the already blessed cell again and to return a single block from 20 to 34, whose four occurrences are fixed, instead of two neighbouring blocks. The two routes check each other: the slice from 26 to 63/2 counts 1 in R and in C2, by different contours. What the receipt does not bring: a saving, nor an answer that one would not have without it.

**Limits of this run.** The sealing, the recall and the second seal were not replayed. The mandate was chosen from within the project.

## Correction of the same day: the stopping criterion of the producer

The reading by Lean showed that the producer stopped as soon as its own sum isolated the integer, whereas the Lean reader recomputes the contributions from the enclosures of the function and of its derivative, which gives a wider interval. On the contour from 20 to 34, the sum of the producer isolated 4 ([3.024; 4.976]) and the recomputation of the reader did not isolate it ([2.963; 5.312]). The counts of the first pass were correct, but two of the tables would not have been accepted by the Lean reader.

The producer `generic_piece.py` now stops when the recomputation of the receiver isolates the count, and its verifier applies the same test. The three arms were rerun under this criterion. The counts, the conclusions and the four refusals are unchanged.

| Arm | Counts | Cell 26–34 | Panels | Duration |
|---|---|---|---:|---:|
| R, with the receipt | 3 and 4, plus 1 and 2 inherited | blessed | 6,144 | 8.17 s |
| C1, without the receipt, same route | 3 and 4 | not concluded | 6,144 | 7.15 s |
| C2, without the receipt, cold | 1 and 2 | blessed | 1,536 | 4.4 s |

The cost gap to the disadvantage of the inherited route widens: 6,144 panels against 1,536. The three pieces already deposited (20–26 generic, 20–26 archived, 26–34) already passed the criterion of the receiver: they have not changed, nor have their fingerprints. Outputs: files `*_receiver_criterion.json` in the same folder. The piece with four tables (base 20, cuts 23, 26, 63/2, 34, counts 1 to 4) is deposited in `check/9_Conclusion/90_Theorem_of_Topimatics/03_The_practice_accumulates/cell_20_34/piece.json`, fingerprint `f3c6de63…8171cb`; the replica of the Lean recomputation isolates its four counts.
