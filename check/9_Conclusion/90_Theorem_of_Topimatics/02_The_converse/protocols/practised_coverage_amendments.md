# Amendments and results of the protocol of practised coverage

The protocol is `practised_coverage.md`, in this folder; `README.md` says what differs from the text sealed before the measurement. What follows was added after the sealing, in date order.

## Amendment, before the relaunch (20 November)

The first launch was stopped at rank 17 (height 72) to add a record, without changing anything in the procedure or the predictions. It was decided to read π in the piece: the piece will carry the enclosure of 1/(2π) that it uses, in the fields `pi_low` and `pi_high`. For each accepted contour, one therefore also records the **smallest number of decimals of π** whose enclosure still lets the receiver isolate the count. The reader currently takes [3.1415; 3.1416], i.e. 4 decimals. Prediction added: 4 decimals suffice below height 150; more are needed where the cumulative count and the panels grow. The sequence of ranks 1 to 100 is fixed in advance and sealed by the fingerprint of this protocol (sha256 ffb4861a… before this amendment). No third party is designated.

---

## Results (20 November, after the relaunch)

Ranks 1 to 101 are isolated; the 226 contours are accepted in 275 s. T_ε depends on the distance to the zero (correlation −0.77 with log η), not on the height (0.12). λ has a median of 0.45 to 0.46. The minimal scale is 2¹⁹ at most; one or two decimals of π suffice. Predictions 1 to 6 are verified; in the amendment, the second half is proved wrong. Detail: `paper/engine/practised_coverage_2026-11-20.md`.

---

## Second amendment, after the results (20 November)

This record is added afterwards; it enters no prediction. The same procedure is replayed: it is deterministic, and one checks that the contours remain identical. Three quantities are read on the boxes of the accepted contour:
- V, the sum of the |contributions|;
- the min of |f| on the boundary;
- the sup of |f′/f| on the boundary.
The length of the boundary is added. The bound of the Lean reader, V ≤ length · sup|f′/f| / 2π, is confronted with them contour by contour.

---

## Result of the second amendment (20 November)

The replay is identical to the first pass, contour for contour. The bound V ≤ length · sup|f′/f| / 2π holds for the 226 contours; the ratio has a median of 0.34, between 0.001 and 0.90. V grows little when η decreases (median 2.6 to 3.7), whereas sup|f′/f| rises up to 7,510. Detail: `paper/engine/practised_coverage_2026-11-20.md`.
