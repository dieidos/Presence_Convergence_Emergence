# Replaying the two counts of the verification rectangle of ζ

The replay of the two Hands requires the engine, available on request through the Risen Learning library. Its two sealed acts are not published; [the receipt extracted from them](palindrome_receipt.json) keeps their fingerprints.

The [arithmetic piece](piece.json) completes these two acts for the rectangle of real part between 3/8 and 5/8, of height 20 to 26, cut at 23. Its SHA-256 is `1fa34a7e5ddd45e4124ece11c5f3ddce030c7ef6935e189231dfc09b56e039da`. A verifier recomputed it with Arb from the two acts, added up the contributions with integers, extracted the single integer of each interval and compared it with the count written in the act; it also rejected four alterations bearing on the parent, the orientation, the cut and a contribution. Without the acts, the piece is checked by the Lean reader below, and the same cell is recomputed from its verification rectangle alone by `generic_piece.py verify cell_20_26/generic_piece.json`.

On each panel, the complex box of the regularised function $f(s)=(s-1)ζ(s)$ excludes zero. The piece also contains the box of its derivative and the contribution to the integral of $f'/f$ divided by $2πi$. The endpoints are rounded outwards. To read the table, divide the two numerators by $2^{48}$.

| Heights | Panels | Lower numerator, real part | Upper numerator | Only integer admitted |
|---|---:|---:|---:|---:|
| 20 to 26 | 512 | 359652324603776 | 766255348709888 | 2 |
| 20 to 23 | 128 | 38486932606848 | 524267019568640 | 1 |

The two imaginary sums contain zero. The argument principle gives integrality and counts the zeros with multiplicity. The factor $s-1$ is invertible on both rectangles.

From the `proof/` project, the reader of the exact verification rectangle is run as follows.

```powershell
lake build Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_31_AliciaCheckedContours
lake env lean --run ../check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/CheckContourPiece.lean ../check/9_Conclusion/90_Theorem_of_Topimatics/03_The_practice_accumulates/cell_20_26/palindrome_receipt.json ../check/9_Conclusion/90_Theorem_of_Topimatics/03_The_practice_accumulates/cell_20_26/piece.json
```

The Lean reader also recomputed the quotients from the boxes of the function and of its derivative. It isolated 2 in [383560531250033, 799487532145417] / 2^48 and 1 in [130515966840408, 522649094837905] / 2^48. These intervals come from the Lean recomputation. The table above records the contributions rounded by Arb and summed by the engine. The [reception theorem](../../../../../proof/Proof/7_The_E_cycle/72_Alicias_Hand/T15_31_AliciaCheckedContours.lean) deduces from them the blessing of the parent and the uniqueness of the lower occurrence, under the pointwise hypotheses that tie each box of the function and of its derivative to ζ on its panel.


## From the jet of the primes to the two counts with multiplicity

The [argument principle](../../../../../proof/Proof/7_The_E_cycle/72_Alicias_Hand/T15_28_AliciaContourCount.lean) identifies, on each of the two rectangles, the normalised integral of the logarithmic derivative with the cardinal of the indices of ζ. The [junction of the panels](../../../../../proof/Proof/7_The_E_cycle/72_Alicias_Hand/T15_30_AliciaPanelSound.lean) proves that the boundary does not vanish and bounds this integral by recombination from the boxes of the function and of its derivative. A modification of the derivatives that sets them all to zero makes the piece refused even when the integral columns stay intact.

The [junction of the jet](../../../../../proof/Proof/7_The_E_cycle/72_Alicias_Hand/T15_32_AliciaJetPanels.lean), imported by `Proof`, also gives `received_from_prime_jet`. It starts from the identity of the Euler product, from the tail of the prime powers and from the Cauchy estimates [formalised in Lean](../../../../../proof/Proof/7_The_E_cycle/71_Presence/T13_11_AliciaPrimeJet.lean). For the delivered piece, the bound on the circle of radius 32 around 20+23i is proved in Lean (`large_at_anchor`, [`T13_13_JetLargeCircle`](../../../../../proof/Proof/7_The_E_cycle/71_Presence/T13_13_JetLargeCircle.lean)), and `received_from_prime_jet_explicit` no longer takes it as a hypothesis. One justification remains to be supplied to the kernel: `JetFit`, the uniform evaluation with margin of the exact polynomial of degree 120 and of its derivative on all the panels; the Arb computation currently produces it. The reception theorem therefore no longer uses the cardinals as hypotheses; its application to this piece remains conditional on the analytic link. Compilation, axioms and replays
