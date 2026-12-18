# Presence, Convergence, Emergence: the Riemann hypothesis practised by Risen Learning

**Alexis Jacquemin** · Dieidos, Paris, France · ORCID: [0009-0007-6713-5259](https://orcid.org/0009-0007-6713-5259) · DOI: [10.5281/zenodo.24686158](https://doi.org/10.5281/zenodo.24686158) · Version 1.0.0

*Designed by a human in France. Assembled with AI.*

> *We do not prove it, but we practise it.*
>
> *To prove it would be to prove that the practice never stops.*
>
> ⁂
>
> *For every presence, convergence emerges.*
>
> *For every convergence, presence emerges.*
>
> *For every emergence, presence and convergence emerge.*

📄 **Read the article:** [English](paper/Presence_Convergence_Emergence_en.pdf) · [Français](paper/Presence_Convergence_Emergence_fr.pdf)<br>
📐 [Lean 4 formalisation](proof/) · 🔁 [Reproduce the computations](#run-it)

An article, its Lean 4 formalisation, and the public computations that can be replayed from this deposit. The article studies a protocol of certified verification of the zeros of the zeta function, and the engine that realises it, Risen Learning. The three parts of this deposit follow the sections of the article: `paper/` says, `proof/` proves in Lean, `check/` recomputes.

<img alt="One deposit, three parts, the sections of the article. paper/ says: the article in English and in French, its figures, LaTeX sources. proof/ proves: Lean 4.29.1 with Mathlib, the 33 objects of the diagram. check/ recomputes: one folder per statement, at the levels short, medium and long. All three follow the sections of the article: section 1 is in paper/ and proof/ only, section 3 in paper/ and check/ only." src="paper/figures/en/readme_deposit.svg" width="100%">

| Status | What this work establishes, and what it leaves open |
|---|---|
| 🟢 **Proved**, in Lean 4, with no hypothesis on the zeros | Forms equivalent to the Riemann hypothesis (RH). The soundness of a protocol that verifies the zeros of ζ one by one: an accepted receipt fixes on the critical line the zero it names, under the correctness of its boxes. RH is true if and only if a public prover, fixed and computable, covers every zero: for each zero counted with multiplicity, there is a finite rank at which it gives an accepted receipt; this rank may depend on the zero (`publicProver_kernel_covers_iff_RH`). |
| 🔵 **Checked by computation** | The 101 zeros of height between 1/2 and 238 lie on the line, checked end to end under the correctness of the boxes and of the enclosure of 1/(2π). These zeros were verified long before; the contribution is the method: the computation can be replayed without the engine. |
| ⚪ **Open in this work** | The completeness of the receipts, an accepted receipt for each zero counted with multiplicity. It is equivalent to RH, which is not proved here. |

A receipt is an act of the engine that an independent verifier has recomputed and accepted; each of its boxes encloses the values of the function on one panel of the contour. The other words are in the [Glossary](#glossary). Some results are conditional, under named hypotheses: see [What is proved, and what remains open](#what-is-proved-and-what-remains-open).

[![2026 timeline. Earliest dated draft on 27 October, Alpöge’s proof on 20 November, manuscript completed on 8 December. Replay preparation began on 1 December. The SDK went live overnight on 14–15 December, the three levels ran on 15–16 December, the records were incorporated on 17 December and the deposit was published on 18 December.](paper/figures/en/timeline.svg)](paper/figures/en/timeline.svg)

[Python SDK on PyPI](https://pypi.org/project/risen-learning/) · [Replay records](check/_tools/results/results.md)

### At a glance

| | You want to | Where, and how |
|:-:|---|---|
| 📄 | **Read** | the article, in English and in French: [`paper/`](paper/) |
| 📐 | **Prove** | the statements of the article (RH is not proved); Lean 4, no `sorry`, three standard axioms: [`proof/`](proof/) and [What is proved](#what-is-proved-and-what-remains-open) |
| 🔁 | **Recompute** | `python check.py short`, then `medium` and `long`: [`check/`](check/) and [Run it](#run-it) |
| 🔏 | **Verify the engine** | its signed receipt, through the Risen Learning SDK: [`check/7z_The_engine/`](check/7z_The_engine/); or `--no-sdk`, offline: its outcomes recomputed |
| 🧭 | **Find your way** | one folder per part of the diagram: [Where things are](#where-things-are) |

**What the engine does.** Risen Learning, the engine of this deposit:

- **produces verifiable acts:** each answer comes with an act that an independent verifier, without the engine, accepts or refuses;
- **seals:** each act is sealed by the engine in service; a copy with one outcome changed no longer holds when the service checks it;
- **keeps what was refused:** a claim refused by the recomputation is sealed as refused, and read "Maybe, if…"; taken up again, it is rectified, and the false act stays written beside its rectification.

For zeros 1 to 100, each act asked of the engine receives a receipt, which the public scripts of `check/` recompute without the engine. The band of pieces goes up to height 238 and holds one more zero, number 101, at height 237.77. More: [risen-learning.com](https://risen-learning.com/).

[Follow the search for zero 47](check/9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/01_Zero_47/README.md). A short Python script uses prime powers to recount the zeros around the reported location and check the recorded decisions offline. The [paper](paper/Presence_Convergence_Emergence_en.pdf) explains when an accepted receipt certifies a zero on the critical line and why obtaining one for every zero is equivalent to the Riemann hypothesis (RH).

## What is proved, and what remains open

<img alt="What is proved, what remains open in this work. Proved, without hypothesis on the zeros. Equivalent to RH: positivity at one width S (1.1.3 (ii), 4.2.9); k_S(c) ≥ 0 for every S > 0 and c (7.3.5); completeness ⇔ RH (C.2). Without RH: an accepted receipt is sound (C.1); Theorem S, the signature (4.2.3). Conditional, under named hypotheses such as PlattTrudgian and TrudgianS: Theorems Q and V (2.2.2, 2.3.3); Λ_R ≤ S_W = 0.5384… (2.3.5); Hand Theorem and Middle Finger Theorem (7.2.5, 7.2.7); the certified window (5.2.6). Open in this work: receipt completeness, proved equivalent to RH; educate to the end (8.7.2), equivalent to RH, proved; BandPositivity, implied by RH for H ≥ 10³. Checked end to end, under sound boxes and the enclosure of 1/(2π): on the 281 pieces of the band, the 101 zeros of height between 1/2 and 238 lie on the line." src="paper/figures/en/readme_status.svg" width="100%">

The completeness of the receipts is equivalent to RH; this equivalence is one of existence, not effective: it amounts to every zero, or its symmetric counterpart 1 − ρ, admitting an isolating rectangle with correct boxes, and the producer is not assumed computable.

<img alt="Lean build log · 10 December 2026 · incremental build, 8,684 jobs, no error, no warning, in 2 parts, 142 then 371 modules; 0 sorry; no declared axiom, no native_decide; 1,715 + 30 heads, 23 in common → 1,722 distinct declarations, whose axioms are printed. The only axioms: propext, Classical.choice, Quot.sound." src="paper/figures/en/readme_lean.svg" width="100%">

**The Lean proof.** The build documented in the deposited log, completed on 10 December 2026, is incremental, in two parts (Mathlib from its cache, the unchanged modules of `proof/` replayed): 142, then 371 modules of `proof/` rebuilt, each part 8,684 jobs with no error, no warning and no `sorry` ([`lean_build.log`](check/_tools/results/lean_build.log)). `proof/` was built again on 12 December 2026 from an empty `.lake`, Mathlib from its cache, with the same result, 8,684 jobs with no warning and no `sorry`; its log, which records only the resumption of the last 282 jobs, is not deposited. No `sorry`, no declared `axiom`, no `native_decide` in `Proof/` or in the Lean readers of `check/`. The 30 head declarations (26 theorem declarations, the two theorem aliases `final_link` and `heart_iff_RH`, and the two tests `VerifyBoxesBin` and `VerifyBoxesDeriv`) depend only on `propext`, `Classical.choice` and `Quot.sound` ([`CheckHeadAxioms.lean`](check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/CheckHeadAxioms.lean)); `#print axioms` follows every dependency, so these 30 lines cover every declaration the heads use. [`check/_tools/lean/`](check/_tools/lean/) prints the axioms of 1,715 declarations, 1,671 theorems and 44 definitions, one file per chapter ([`CheckAllAxioms.names.txt`](check/_tools/lean/CheckAllAxioms.names.txt)); 23 of them are also among the 30 heads, so the two lists cover 1,722 distinct declarations, 1,692 beyond the heads. To check the axioms of a statement yourself, put `import Proof` and `#print axioms <name>` in a file `Check.lean` in `proof/`, then run `lake env lean Check.lean`.

The head statements of the article, in plain words, with their Lean name and their status. Each Id leads to the statement in the README of its section of `check/`, with its Lean declarations and its replays; the column "In the article" gives the name under which the article states it. Notation (the article's table of notation and Definition 1.2.3): k_S(c) is the smoothed density of a translate, at width S and centre c; Q_S(G) = Σ_ρ G(γ_ρ)²; Λ_R = inf{S > 0 : k_S(c) ≥ 0 for every c}, and RH ⇔ Λ_R = 0 (Corollary Λ, § 2.3).

**Scope of the formalisation.** Lean checks the Lean declarations named here, not the written proofs of the article, which may follow another route. That each declaration says what the article says is read by hand: the README of each section of `check/` gives, statement by statement, the declarations to compare. Clauses marked "not formalised" or "outside Lean" in the article are not covered. Status words are those of the article (§ 1.1): "Proved" means proved in the article; the Lean column names the declaration that covers it, the Scope column what that declaration does not cover.

| Id | In the article | In plain words | Lean | Status | Scope |
|---|---|---|---|---|---|
| [1.1.3 (ii)](proof/Proof/1_Framework/README.md#1.1.3) · [4.2.9](check/4_Entry_before_P/README.md#4.2.9) | Main Theorem (ii); Corollary D′ (§ 4.2) | At one fixed width S > 0, RH holds if and only if Σ_ρ G(γ_ρ)² ≥ 0 for every finite real combination G of Gaussian translates. The negative index of this form is the number of distinct pairs of zeros off the line, when it is finite. | `rh_of_translates_density` | Proved | Without named hypothesis. The signature gives the direction positivity ⇒ RH; the direction RH ⇒ positivity is `form_eq_of_pure` with `pure_of_RH`. The negative index, when it is finite: `RigidityFull.neg_index_exact`; when it is infinite, every dimension is reached: `RigidityFull.neg_index_infinite`. |
| [1.1.3 (iii)](proof/Proof/1_Framework/README.md#1.1.3) | Main Theorem (iii); Proposition N (§ 5.1) | No upper bound on the prime sum P_S(c), uniform for c ≥ H, does better than B(S); under the prime number theorem, a lower bound of the form of Theorem W, fed by a bound uniform in the centre, holds only for S ≥ (1 − o(1))/(2√(log log c)). | `uniform_bound_floor` | Proved for the first claim, Conditional for the asymptotic part | The first claim, with no hypothesis: `HalfNotch.uniform_bound_ge_W`; the asymptotic part under `PrimeNumberTheorem`, for a bound uniform in the centre. |
| [1.5.2](proof/Proof/1_Framework/README.md#1.5.2) | The equivalent forms | RH is equivalent to each of the eight forms of § 1.5; in Lean, the index S₀ (positive), the width S > 0 and the height H are parameters of these equivalences, with the zeros below H on the line (empty for H ≤ 0). | `rh_iff_property` | Proved | The content lies in the equivalences between the families. |
| [2.1.1](check/2_Emergence/README.md#2.1.1) | Theorem T (i), Emergence | If all the zeros are on the critical line, Q_S(G) converges absolutely and Q_S(G) ≥ 0 for every S > 0 and every combination G. | `emergence_RH` | Proved | With RH, the summability is proved (`emergence_RH`; for translates, `EmergencePositivity.emergence_transl`); the general form `emergence` assumes it (`hs`). |
| [2.2.2](check/2_Emergence/README.md#2.2.2) | Theorem Q | Below the verified height H of Platt and Trudgian, Q_S(G) is bounded from below by the sum of the squares G(γ)² over the verified zeros, minus an explicit error ε_S(L)‖a‖₁² that decays with the margin L. | `thmQV_theoremQ_rs` | Conditional | Under `PlattTrudgian` and `TrudgianS`. |
| [2.3.3](check/2_Emergence/README.md#2.3.3) | Theorem V | For every width S ≤ σ, k_S(c) > 0 as long as the centre c stays at a distance μ*(σ) below the verified height H. | `thmQV_theoremV_rs` | Conditional | Under `PlattTrudgian`, `TrudgianS`, `LowZeros` and the admissibility numbers (R < 1, G₁) certified in balls outside Lean; `LowZeros` is proved from `TrudgianS` for γ₁ = 62 (`lowZeros_of_gap`). |
| [2.3.5](check/2_Emergence/README.md#2.3.5) | Theorem W (§ 2.3); Main Theorem (iv) | Without any hypothesis on the zeros, the archimedean density is set against the worst fluctuation of the primes: k_S(c) > 0 for c ≥ 10³ as soon as S ≥ S₀(c), and the threshold S₀(c) decreases to 0. Under `PlattTrudgian` and `TrudgianS`, Λ_R ≤ S_W = 0.5384307…. | `theorem_W_fine`, `lambdaR_le_S_W_cert` | Conditional (Proved for S ≥ S₀(c)) | Proved for S ≥ S₀(c), as an implication; Λ_R ≤ S_W: Conditional, under `PlattTrudgian`, `TrudgianS` and the numbers certified in balls outside Lean; the upper bounds on S₀ are certified in balls outside Lean; the limit of S₀ under `PrimeNumberTheorem`. The signature is the lower bound of k_S(c) by the bracket of Theorem W; it takes `ExplicitFormula` and `BinetBound`, both proved for ζ (`ZetaUnconditional.explicitFormula_zeta`, `ClauseC.binetBound`). The decrease of S₀: `SignW.S0W_strictAntiOn`; the positivity for c ≥ 10³: `WRange.index_W_all_c`; the limit: `NPrimeExact.S0W_index`. |
| [4.2.3](check/4_Entry_before_P/README.md#4.2.3) | Theorem S | For a finite configuration of p real points and r pairs off the line, if the evaluation rows of the translates at these points — a(γ) at each real point, and u_j, v_j with a(γ_j + iδ_j) = u_j + i v_j — are linearly independent, the matrix W has exactly p + r positive and r negative eigenvalues: the signature counts the pairs off the line. | `theoremS_translates` | Proved | — |
| [5.2.6](check/5_The_P_cycle/README.md#5.2.6) | Theorem 5.2.c, the window | On a window [H, H + L] above a verified height H, k_S(c) > 0 for every width S ≥ S*, the width certified by the chain. | `window_full_cert` | Certified, under the stated no-FMA condition | An implication from `WindowCertificate`, established outside Lean; under `PlattTrudgian`, `TrudgianS` and three numbers certified in balls. |
| [7.1.4](check/7_The_E_cycle/README.md#7.1.4) | Theorem A, Presence | The trace computed from the primes counts the zeros of a window, whatever their real part, with an error bounded zero by zero. | `count_free` | Proved | Lean proves the count with points 1, 3 (in modulus) and 4, and keeps the sum over the exterior zeros without the bound of point 2; the trace is the spectral one, equal to the prime side by `explicitFormula_zeta`. |
| [7.2.5](check/7_The_E_cycle/README.md#7.2.5) | Hand Theorem | For a zero ρ₁ of deviation δ and the two centres x₁ ± t: (0) for every world of zeros, k₊ + k₋ = ½(Q_S(G₊) + Q_S(G₋)), and on the pair Q_S(G₊) = 8M_S(t) cos²θ, Q_S(G₋) = −8M_S(t) sin²θ; (a) if the zero is isolated, max(k₋, k₊) is bounded from above by 2M_S(t) cos 2θ plus explicit tails, and from below without hypothesis. | `hand_two_levels` | Conditional | Under `TrudgianS`. (0): `hand_two_levels`, on finite families (series: `RigidityFull.two_levels_series`), proved; (a): `HandClauses.clause_a`, under `TrudgianCount` and `SlabCount`, which follow from `TrudgianS`; the lower bound: `HandClauses.hand_max_lower`. |
| [7.2.7](check/7_The_E_cycle/README.md#7.2.7) | Middle Finger Theorem | For a zero off the line near a verified height, k_S at its ordinate is bounded from below by 2e^{δ²/S²} minus what the other zeros off the line can remove. | `middle_exclusion` | Conditional | Under `TrudgianS`, through `trudgianCount_rs` and `slabCount_of_windows`. |
| [7.2.14](check/7_The_E_cycle/README.md#7.2.14) | Witness theorem | There is a unique point t_χ > 0 where θ = χ; there, the deepest two-wheel witness for the pair alone takes the value −8M_S(t_χ) δ²/(δ² + t_χ²). | `exists_atChi` | Proved | The signature gives the existence of t_χ; its uniqueness is `PairBridge.atChi_unique`, its value `PracticeWitness.witness_value`; that it is the deepest point: `PairBridge.pair_min_at_chi`. |
| [7.3.1](check/7_The_E_cycle/README.md#7.3.1) | Implication II | For every S > 0 and every integer k ≥ 2, the heat flow of width σ, σ² = S²(1 − 1/k), carries k_{S/√k} to k_S, whatever the real parts of the zeros. | `implication_II_flow` | Proved | — |
| [7.3.2](check/7_The_E_cycle/README.md#7.3.2) | Theorem T (ii), Convergence | If the largest deviation δ of the zeros from the line is positive and attained at an ordinate γ₀ ≠ 0, an explicit difference of two translates D_S has Q_S(D_S) < 0 for every sufficiently small width S. | `convergence_small_widths` | Proved | — |
| [7.3.5](check/7_The_E_cycle/README.md#7.3.5) | Theorem R (§ 7.3); Main Theorem (i) | RH holds if and only if the smoothed density k_S(c) is ≥ 0 for every width S > 0 and every real centre c. A zero off the line, of multiplicity m, contributes exactly −2m e^{(δ₁² − t²)/S²} at a suitable centre and width. | `implicationIII_iff_RH` | Proved | Without named hypothesis. The direction k ≥ 0 ⇒ RH: `pure_of_k_nonneg` then `RH_of_pure`; the converse: `pure_of_RH` then `k_nonneg_of_pure`. The pair, with multiplicity m: `ConvergenceFull.one_translate_witness`; the single pair: `quarter_turn_pair`. |
| [8.7.1](check/8_AF/README.md#8.7.1) | From hand to hand, the theorem of education | From hand to hand: a hand is blessed if and only if the previous one is and its slice is; transmitting keeps the verdict. | `step_iff` | Proved for the step | The step is proved. The closure, the initial block blessed and every slice blessed, is open; its equivalence with RH is proved (`closure_iff_slices`, `zeta_slices_iff_RH`). |
| [8.7.2 (to the end)](check/8_AF/README.md#8.7.2) | § 8.7, To educate is to fill a slice | Every step from hand to hand succeeds: to educate to the end is to fill every zero. | `zeta_educate_to_the_end_iff_RH` | Open | Its equivalence with RH is proved, a rereading; that the step succeeds at every slice is not. |
| [8.7.2 (covering)](check/8_AF/README.md#8.7.2) | § 8.7, Covering, filling: RH as an approach | The midpoint of a zero and of its reflection is always on the critical line, whatever the defect: no property of the midpoint alone decides whether an arbitrary point of the plane is filled. | `cover_cannot_decide_fill` | Proved | Elementary: the midpoint forgets the real part. Filling, for ζ, is RH (`zeros_fill_iff_RH`): open, its equivalence with RH proved. |
| [8.7.2 (the chain)](check/8_AF/README.md#8.7.2) | § 8.7, Filling does not close by itself | In a uniform chain of coupling b ≥ 0, the pivots stay positive if and only if b ≤ ½; under the two-fixed-point hypothesis in § 8.7, earlier mirror restrictions do not guarantee that the next slice is blessed. | `chain_pivots_pos_iff` | Proved | Filling does not close by itself (`education_does_not_reach_next_slice`). |
| [8.7.2 (0.382)](check/8_AF/README.md#8.7.2) | § 8.7.c, The crossing at 0.382 | From the point to the circle, pivot and coupling cross exactly once, at 2·lag = (3 − √5)/2 ≈ 0.382. | `passage_crossing` | Proved | Algebra of the pair. The crossing is imposed by the passage from the point to the circle; that it is the notch of the Hand is the author's reading. |
| [C.1 (soundness)](check/9_Conclusion/README.md#C.1) | Conclusion, table: Soundness | An accepted receipt fixes on the critical line the occurrence it names. | `accept_sound` | Proved | Without RH. The correctness of the boxes is a premise of acceptance, proved for the binary pieces accepted by the box test (next row); with the completeness of the receipts (last row), soundness gives RH. |
| [C.1](check/9_Conclusion/README.md#C.1) | The receipt theorem | If every accepted receipt tells the truth (soundness), and if there exists a producer, an arbitrary function not assumed computable, of an accepted receipt for each occurrence that a second verifier can designate, copies included (completeness), then RH holds. | `rh_of_engine_receipts` | Proved | The implication is one of existence, not effective. Completeness is open (last row). |
| [C.1 (boxes)](check/9_Conclusion/README.md#C.1) | Conclusion, table: Correctness | An accepted box contains the true value of the function on its panel. | `verifyBoxesBin_sound` | Proved for the binary pieces accepted by the box test | The other verifiers keep the correctness of the boxes as a visible premise. |
| [C.2](check/9_Conclusion/README.md#C.2) | The converse | RH holds if and only if there exists a producer, an arbitrary function not assumed computable, whose receipts accepted by the full verifier cover every zero occurrence; the equivalence is one of existence, not effective. | `receipts_iff_RH_full` | Proved | Acceptance permits the occurrence or its symmetric counterpart 1 − ρ. It uses sound boxes and a valid enclosure of 1/(2π). The occurrence must belong to the certified cell or slice. The order branch equates its order with the count, and the thin branch bounds the relevant count by one. |
| [C.2 (public prover)](check/9_Conclusion/README.md#C.2) | The converse | A fixed public prover covers every occurrence if and only if RH is true; no explicit bound on the rank is established here. | `publicProver_kernel_covers_iff_RH` | Proved, without a named hypothesis | The fixed prover uses the same full verifier as C.2, including its order and thin branches. Coverage remains open in this work. |
| — | Overview, "In standard terms"; The engine, First Hand: wide and thin cuts | On the 281 pieces of the band, 57 wide and 224 thin, built by the public piece program, Lean reads that every zero of height strictly between 1/2 and 238 is on the critical line; their number is 101. | `verified_up_to_of_cuts` | The theorem `verified_up_to_of_cuts` is proved; on the 281 pieces, its hypotheses are checked by the Lean program CheckVerifiedHeight, not by a kernel-checked instance; under the correctness of the boxes and of the enclosure of 1/(2π) | An end-to-end verification; the junction heights are excluded by the sound boxes, outside the Lean statement; the count 101 comes from the scripts; nothing new about ζ, RH being verified far beyond (Platt–Trudgian). |
| — | Conclusion, table: Completeness | Completeness of the receipts: every requested occurrence receives an accepted receipt. It is the practised form of RH, the engine's share. | `receipts_iff_RH_full` | Open | Its equivalence with RH is proved (the Lean name); receipt completeness is not. |
| — | § 8.7, The band | `BandPositivity`: at every centre with absolute value at least H, the smoothed density is ≥ 0 at every width S ≥ 2√R_ζ. For ζ above 10³, Theorem W already gives this at S ≥ S₀, leaving the band [2√R_ζ, S₀); it closes the bracket of widths (Definition 1.2.6) at each notch δ > 0 above max(H, c₀(δ)), where c₀(δ) comes from the prime number theorem. | `hand_closed_of_band` | Conditional, under `BandPositivity` and `PrimeNumberTheorem` | `BandPositivity` itself is open: RH implies it for H ≥ 10³ (`band_of_implIII`), the converse is not proved. The step from a closed notch to the absence of zeros of larger defect is not in the Lean. |

Appendix B of the article lists every statement. Lean takes two named hypotheses as anchors of its path: `PrimeNumberTheorem` and `WeightedHilbert`, at the theorems T4 and T6 of the Topimatics diagram; the statements above also name others (`PlattTrudgian`, `TrudgianS`, `LowZeros`, `WindowCertificate`…). `ExplicitFormula` and `BinetBound` are proved for ζ. The full list, with what each one says and where it is used: [`proof/HYPOTHESES.md`](proof/HYPOTHESES.md). The Lean readers of the pieces are in [`04_Soundness/`](check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/); `check.py` runs them, and each step of [`lean.json`](check/_tools/steps/lean.json) gives the command and its arguments. One reader runs by hand only, `RequestCalendar.lean` (the decoder `requestAt`): its command and its six expected replies are in [`04_Soundness/README.md`](check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/README.md). An accepted piece establishes the arithmetic of the counts; its conclusions hold under the soundness of the boxes. The theorem of receipts is a specification: its prover is indexed by a number of steps, and Lean models neither computability nor time. For the public prover (C.2), computability applies to the prover; Lean defines `acceptFull` as `noncomputable`.

**Bound on S(T) (§ 2.2, Theorem Q).** [Bellotti and Wong (2025)](https://arxiv.org/abs/2412.15470v2) report an error in Trudgian’s 2014 proof. The same numerical bound follows from Platt’s computation in (1.2) up to T = 30,610,046,000 and from Theorem 1.4 with the third row of Table 2 above that height. The article gives the comparison. `TrudgianS` remains an explicit hypothesis in Lean.

**Alpöge's proof.** A proof of RH in Lean 4 has been published by L. Alpöge (2026); the article puts it in perspective (§ 1.4). “Open” means: not proved in this work. The results of this deposit do not rely on that proof.

**What the limitation says.** The limitation we establish (§ 8.7) concerns the structural assumptions alone. It is not a theorem about the unprovability of RH.

## Where things are

<img alt="One folder per part of the diagram: the Topimatics diagram, T1 to T16, and the folder of proof/Proof/ and check/ for each part. 1_Framework/ (T1), 2_Emergence/ (T16), 4_Entry_before_P/ (T2, T3), 5_The_P_cycle/ (T4 to T7), 6_The_C_cycle/ (T8 to T11), 7_The_E_cycle/ (T13, T15, T14, T12; T13 also has files in 6_The_C_cycle/), 8_AF/ (the edge from T15 to T16), 9_Conclusion/ (the whole diagram); check/ has the same folders except 1_Framework/, plus 3_Enumerating_the_zeros/ and 7z_The_engine/. A file proof/Proof/&lt;folder&gt;/T08_*.lean belongs to the group for T8." src="paper/figures/en/readme_map.svg" width="100%">

| Folder | What it holds |
|---|---|
| [`paper/`](paper/) | The article in English and in French (`Presence_Convergence_Emergence_en.pdf`, `…_fr.pdf`); `source_en.zip`, `source_fr.zip`: the source of each edition, delivered as LaTeX (`main.tex`, for XeLaTeX), with its figures (unzip, then run `xelatex main.tex` three times; fonts Libertinus Serif, Sans and Math, DejaVu Sans Mono); `figures/en/`, `figures/fr/`: the 44 figures, `fig00.png` to `fig43.png`, in reading order. The links of the article lead to `check/` and `proof/`. |
| [`proof/`](proof/) | The Lean formalisation: `Proof/<section>/[<subsection>/]<file>`, three levels at most, with the numbers and titles of the article; one README per section. The named hypotheses: [`proof/HYPOTHESES.md`](proof/HYPOTHESES.md). |
| [`check/`](check/) | The replay of the computations: one folder per section of the article, as in `proof/Proof/`; inside, one folder per statement it establishes. A statement with no folder is covered by Lean alone, or has no computation. Each section folder has a README: its folders, their steps, and its statements one by one, with their Lean names and replays. The register of numerical results records which values were recomputed: [`check/_tools/results/results.md`](check/_tools/results/results.md) (what is not replayed: its § 5). |

The article is in English and French. The documentation is in English. The sealed [trace of zero number 47](check/9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/01_Zero_47/trace.json) preserves its French field names and request. Its [glossary](check/9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/01_Zero_47/GLOSSARY.md) gives their English meanings.

**File names in `proof/`.** `T<vertex>_<NN>_Name.lean` for a vertex of the Topimatics diagram (T01–T16), `A<edge>_<NN>_Name.lean` for an edge (A01–A16), `AF_<NN>_Name.lean` for the final edge, `Alicia_<NN>_Name.lean` for the engine's own cycle (§ 1.4), `NNN_Name.lean` for the path; `<NN>` is the order of reading. The three cycles of the diagram are: `5_The_P_cycle/50_First_Hand/`, `6_The_C_cycle/60_Second_Hand/` (the verifiers of the theorem of receipts), `7_The_E_cycle/70_Third_Hand/`. Each object has a link (`…_Link`) that its Part imports; the other files of the object are its supports, or are imported by `proof/Proof.lean` and the readers of check/.

**Reading the proof from the diagram.** The Topimatics diagram (figure 4 of the article) fixes 33 objects: 16 vertices T1–T16, 16 edges A1–A16 and the edge AF, from T15 to T16 ([`AF_17_Topimatics.lean`](proof/Proof/8_AF/AF_17_Topimatics.lean)). The proof is a single pass over it: the root [`000_RiemannHypothesisPractice.lean`](proof/Proof/000_RiemannHypothesisPractice.lean) reads T1 → T16, then the eight Parts `001`–`008` (each brings two vertices and two edges to its section, and only assembles), then AF, then the return T16 → T1 → P → C → E.

| Part | File | Objects |
|---|---|---|
| 001 | [`Entry_ResumptionRigidity`](proof/Proof/4_Entry_before_P/001_Entry_ResumptionRigidity.lean) | T2, T3 · A1, A2 |
| 002 | [`CycleP_BarrierWindow`](proof/Proof/5_The_P_cycle/002_CycleP_BarrierWindow.lean) | T4, T5 · A3, A5 |
| 003 | [`CycleP_ReadingsCentres`](proof/Proof/5_The_P_cycle/003_CycleP_ReadingsCentres.lean) | T7, T6 · A6, A4 |
| 004 | [`CycleC_ClassesTransmission`](proof/Proof/6_The_C_cycle/004_CycleC_ClassesTransmission.lean) | T8, T9 · A9, A11 |
| 005 | [`CycleC_MarginReception`](proof/Proof/6_The_C_cycle/005_CycleC_MarginReception.lean) | T11, T10 · A12, A10 |
| 006 | [`CycleE_PresenceHand`](proof/Proof/7_The_E_cycle/006_CycleE_PresenceHand.lean) | T13, T15 · A7, A13 |
| 007 | [`CycleE_ConvergenceSquares`](proof/Proof/7_The_E_cycle/007_CycleE_ConvergenceSquares.lean) | T14, T12 · A14, A16 |
| 008 | [`Topimatics`](proof/Proof/9_Conclusion/008_Topimatics.lean) | T1, T16 · A8, A15, then AF |

The cycles are P = T4-T5-T7-T6, C = T8-T9-T11-T10 and E = T7-T13-T15-T14-T12-T11-T9-T8.

## Run it

First, `sha256sum -c SHA256SUMS` at the root checks that every file is the one published. On Windows, in PowerShell, at the root, this prints nothing when every file matches:

```text
Get-Content -Encoding UTF8 SHA256SUMS | ForEach-Object { $h, $f = $_ -split '  ', 2; if ((Get-FileHash -LiteralPath $f -Algorithm SHA256).Hash -ne $h) { "FAILED: $f" } }
```

The check replays the computations of the article, then compares each result with the committed file. A discrepancy does not stop it: every step runs, and the failed steps are listed at the end. Some steps go through the Risen Learning SDK: the service checks the seal of the engine's receipt against the engine in service, through the SDK gesture `decide`, given the receipt (signed in with Google or Microsoft to reach it), and the engine re-demonstrates its answers. Versions, machine and Rust: [Environment](#environment).

**Resources.** Disk: the compiled Mathlib files that `lake exe cache get` fetches (a few GB), the Lean build in `proof/.lake/`, and `check/_work/`, a copy of `check/` (39 MB) with the outputs. Memory: about 32 GB for the long check, which builds the Gram certificates of § 7.4; with less, limit the Lean threads ([Lean](#lean)). Cores: the steps run one after the other; within a step, Lean and some certificates use several cores ([Machine](#machine)).

<img alt="Running the check: once, then one level. Install, with Python 3.13 in a virtual environment: python -m pip install -r check/requirements.txt, python -m pip install risen-learning. Sign in to the SDK with Google or Microsoft: risen-learning login. Prepare Lean: cd proof, lake exe cache get. Then, from check/: short, under an hour, the receipt verified (python check.py short); medium, about 2 h, the receipt verified (python check.py medium); long, about half a day, the receipt verified and the engine re-demonstrated (python check.py long). Without the SDK: python check.py short --no-sdk. At the end: risen-learning logout." src="paper/figures/en/readme_check.svg" width="100%">

**1. Install (once)**

From the root of the deposit, in a virtual environment with Python 3.13:

```text
python -m venv .venv
.venv\Scripts\activate              # Windows; on Linux and macOS: . .venv/bin/activate
python -m pip install -r check/requirements.txt
python -m pip install risen-learning     # for the steps through the SDK; the archived replays used 0.1.0
```

Long check only: a stable Rust toolchain, `rustc` (1.99.1 was used), for example from [rustup.rs](https://rustup.rs); see [Rust](#rust-long-check).

**2. Sign in to the SDK (once)**

```text
risen-learning login
```

Sign in with Google or Microsoft: a code is shown, to type on the dieidos page. No token is shown, exported or set in a variable.

What is sent to the service:

- at sign-in, your Google or Microsoft identity, which opens your personal space at dieidos;
- the names of the sessions and of the trails, each with a run number drawn at random;
- the acts of the trails, one per zero number in order, each an outcome and its confidence;
- the questions "What if?" (which acts to leave out, which to suppose) and the rectifications of the Third Hand;
- the receipts to verify;
- with every call, your sign-in, the service's session number, the SDK's name and version, the version of Python, and your network address, as any connection carries.

The zero numbers, the public pieces and the version of the check are not sent.

**3. Prepare Lean (once)**

```text
cd proof
lake exe cache get
```

Lean 4.29.1, installed with [elan](https://github.com/leanprover/elan). Every level builds the cone of the head statements; the long check builds all of `proof/`.

**4. Run, from `check/`**

```text
cd ../check
```

| Level | Command | Planned steps | Planning estimate | Through the SDK |
|---|---|---|---|---|
| short | `python check.py short` | 107 | under an hour | the engine's receipt verified |
| medium | `python check.py medium` | 173 | about 2 h | the engine's receipt verified |
| long | `python check.py long` | 269 | about half a day | the receipt verified, and the engine re-demonstrated (its three steps and the read-back) |

These approximate durations are based on [the replay record](check/_tools/results/results.md). Short and medium use elapsed run time. Long uses the sum of step times across sessions, excluding interruptions and restart overhead. Allow additional time for setup, builds and checkpoints. Without a level, `python check.py` runs every step at the article's size, as long does.

**Resumable checks.** To run in batches, extract the separate `replay_annotated.zip` (a file of the release and of the Zenodo record) beside SHA256SUMS in a fresh copy. Follow REPLAY_BATCHES.md. Use `python replay_batches.py long --one-batch` to pause after a batch and repeat to resume. The JSON level settings determine the scope. A batch closes at a change of scientific unit, at the end of the level or after a completed step brings the batch to 45 minutes or more. An individual step may exceed this target.

The replay levels are cumulative. Short covers Presence, medium adds Convergence and long adds Emergence. The six settings for each level are defined in [`check/levels/short.json`](check/levels/short.json), [`medium.json`](check/levels/medium.json) and [`long.json`](check/levels/long.json).

| Setting | short | medium | long | What it sets |
|---|---|---|---|---|
| `isolation_height` | 50 | 120 | 238 | the height up to which the band of pieces isolates every zero |
| `zero_numbers` | [1, 10] | [1, 38] | [1, 100] | the zeros received, numbers a to b inclusive; each lies below the isolation height |
| `presence` | true | true | true | the steps and Lean readers of Theorem A, and the steps that serve every theorem |
| `convergence` | false | true | true | those of Theorem T (ii), in [`7_The_E_cycle/73_Convergence`](check/7_The_E_cycle/73_Convergence/) (not the C cycle); like `emergence`, it also runs the moderate steps |
| `emergence` | false | false | true | those of Theorem T (i), Lemma H and Theorem W; emergence also runs the costly certificates (§ 5.2, § 7.4) |
| `lean_from_scratch` | false | false | false | build Lean again without its cache |

Long is the article: its values, every step, and all of the Lean of `proof/`. Short and medium are reduced instances: each is compared with the values published for its size, never with the article's. Every level builds the cone of the head statements; each step keeps the article's X whatever the level, and the report shows it.

The full replay compares the engine’s answers for zero numbers 1 to 100 with [`expected.json`](check/7z_The_engine/expected.json) through the Risen Learning SDK. The receipts `honest.json` and `altered_rectified.json` are sealed the same way. Anyone can seal them again through the SDK, with an ordinary Google or Microsoft sign-in, from `check/7z_The_engine/`: `python redemonstrate.py` compares the engine's new answers with `expected.json`, the reference of zeros 1 to 100; `python redemonstrate.py --write-expected` writes them over that file, and `sha256sum -c SHA256SUMS` then reports it as changed if they differ.

For other sizes, copy [`check/levels/demo.json`](check/levels/demo.json) to `check/my_level.json`, set its six settings, and run, from `check/`, `python check.py my_level.json`. `check.py` refuses a level unless `isolation_height` is an even integer from 16 to 238 (the end of a cell of the practised coverage), `zero_numbers` is [a, b] with 1 ≤ a ≤ b ≤ 100, every zero received lying below the isolation height, and `presence` is true. A size with no published value is checked by its own script and by Lean, and reported as beyond the published instances. What no level replays is listed in [`results.md`](check/_tools/results/results.md) § 5.

Steps are grouped as fast, moderate, slow or Lean. Among the selected theorems, fast and Lean steps are always selected. Moderate steps normally require `convergence` or `emergence`, and slow steps normally require `emergence`. A step with a size-specific command runs at the requested size regardless of cost. For example, short includes `hundred_receipts` and `band_238`.

**Without the SDK**

```text
python check.py short --no-sdk
```

This works with any level. The steps through the SDK (`engine_receipt_sdk`, `engine_replay`) are not run, neither passed nor failed. Everything else runs without an account, and without the network once the Lean cache has been fetched (step 3). The outcomes the receipt seals are still recomputed offline (`engine_outcomes_offline`). The steps through the SDK are also not run when no one is at a terminal to sign in. The SDK keeps what opens your trails in the system's credential store; on a machine without one (a server, a container, a CI, a Linux without a desktop session), the scripts of `check/7z_The_engine/` stop with exit code 3, and `check.py` records `engine_receipt_sdk` and `engine_replay` as not run.

**At the end**

```text
risen-learning logout
```

This signs you out of the SDK. It does not erase your personal space at dieidos: what is kept, and how to have it erased, is at https://risen-learning.com/privacy (sections 4, 6 and 9).

**Output.** The computation outputs are under `check/_work/`, and Lean builds under `proof/.lake/`. Python may also create `__pycache__/` beside imported modules. The check writes `_work/summary.json` and `_work/run.json`, which records the machine, versions, seed, durations per cost, `no_sdk`, and the steps not run. The result is `check/_work/report.md`, laid out like a CODECHECK certificate; `check/_work/junit.xml` carries the same results for CI tools. The exit code is 0 if no step failed, 1 otherwise. A step not run does not fail: with `--no-sdk`, or with no one at a terminal, the exit code can be 0 without the online steps; `run.json` lists them under `not_run`, and the report shows them.

**The engine.** The code of the Risen Learning engine is not published: what it does is asked of it through the SDK (Python package `risen-learning`; TypeScript and Rust in the same repository, [github.com/dieidos/Risen-Learning](https://github.com/dieidos/Risen-Learning)); access to the engine is through the Risen Learning library, at https://risen-learning.com/. The check has the engine's signed receipt verified online against the engine in service, through the SDK gesture `decide`, given the receipt, and compares the sealed outcomes for the level's zero numbers, at every level, offline with those read from the public pieces; their acceptance is recomputed from the primes, at every level as well ([`check/7z_The_engine/`](check/7z_The_engine/)); zero number 47 is recounted from the primes ([`01_Zero_47/`](check/9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/01_Zero_47/)). The formal proofs and public arithmetic run independently of the engine. Measurements made only by the engine have no public replay. Section 5 of the [results register](check/_tools/results/results.md) also distinguishes stored window-chain data from the checks that are replayed.

## Environment

The replays in `check/` were run with the versions below. The online steps also require the Risen Learning SDK.

### Machine

The durations in [`results.md`](check/_tools/results/results.md) were measured on one machine: AMD Ryzen 9 6900HS (8 cores, 16 threads), 32 GB of memory, Windows 11 (64-bit). The steps run one after the other; within a step, the Lean builds, the kernel sample of boxes and some numerical certificates use several cores (`main_gw`, § 5.2: 12 processes).

### Python

Python 3.13 (64-bit), in a virtual environment:

| Package | Version | Used for |
|---|---|---|
| python-flint | 0.9.0 | all ball (Arb) computations |
| numpy | 2.5.1 | sieves, phases, sums |
| mpmath | 1.4.1 | high-precision special functions |
| scipy | 1.18.1 | `erfc` and a few numerical steps |
| cvxpy | 1.9.3 | sums-of-squares certificates (`7_The_E_cycle/74_Band_squares/04_Observation_7_4_b/`) |
| clarabel | 0.11.1 | solver used by cvxpy |
| risen-learning | latest; 0.1.0 in the archived replays | the steps `engine_receipt_sdk` and `engine_replay` only: the engine's receipt verified, and the engine re-demonstrated, online with the SDK (`7z_The_engine/`) |

Install and sign-in: [Run it](#run-it).

`check.py` requires exactly these versions of the Python packages, except `risen-learning`, and refuses to start otherwise. Run directly, the scripts may work with other recent versions, but double-precision and solver outputs can then differ in their last digits, beyond the tolerances stated in [`results.md`](check/_tools/results/results.md). The version of Python itself is not checked: use 3.13.

mpmath must be 1.4.1: with 1.3.0, some medians already differ in the ninth digit.

Scripts are run as `python -I -X utf8 <script> <arguments>` from their own folder; each script finds its neighbours relative to its own location. `check.py` does this for every step.

### Lean

| | |
|---|---|
| Toolchain | `leanprover/lean4:v4.29.1` (`proof/lean-toolchain`) |
| Mathlib | v4.29.1 (`5e932f97dd25535344f80f9dd8da3aab83df0fe6`) |
| Other dependencies | pinned in `proof/lake-manifest.json` |

```text
cd proof
lake exe cache get
lake build
```

`lake exe cache get` downloads the compiled Mathlib files of the pinned commit, then `lake build` builds the whole tree. Run every command from `proof/`, so that elan reads `lean-toolchain`. If the cache is no longer served, `lake build` compiles Mathlib itself from the pinned sources: the same result, several hours more (not measured), and a few GB of disk. The 16 instances of the Gram certificates of § 7.4 (`Proof/7_The_E_cycle/74_Band_squares/T12_25_…` to `T12_40_…`) are the modules that take the most memory; the path of the 33 anchors and the conclusion alone build without them:

```text
lake build Proof.«000_RiemannHypothesisPractice» Proof.«9_Conclusion».«008_Topimatics»
```

Lake runs one Lean process per module, as many as the machine has threads; below about 32 GB of memory, limit them: `LEAN_NUM_THREADS=4 lake build` (PowerShell: `$env:LEAN_NUM_THREADS=4; lake build`).

The Lean readers and checks of `check/` are in `check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/` and next to the pieces they read; the steps of `check/_tools/steps/lean.json` run them from `proof/`, after `lake build`: a step `lean` with `lake env lean --run <file>.lean <arguments>`, a step `lean_check` with `lake env lean <file>.lean`, whose output is its `#print axioms`. A step `lean` compiles and runs its program: the kernel checks that the program is well typed, but its output rests on the Lean compiler and runtime, and on the files it reads; a step `lean_check` is checked by the kernel. Run a single `lake build` at a time: two concurrent builds write the same `.lake/build` files and fail.

### Rust (long check)

The off-line-pairs certificate in `check/2_Emergence/08_Theorem_W/` calls two small programs whose Rust sources are shipped in its subfolders `certificate_053/` and `cascade_slicing/`. The step `off_line_pairs_build` (long check, `emergence`) compiles them with `rustc -O` before the long steps use them, so a stable Rust toolchain must be installed for the long check; the short and medium checks need none. They were compiled with rustc 1.99.1. The two programs are named `enum_cert.exe` and `cascade.exe` on every system: the step sets these names with `rustc -o`, and the scripts call them by these names.

## Glossary

| Word | Meaning | Article; Lean |
|---|---|---|
| mirror | The reflection ρ ↦ 1 − ρ̄ across the critical line. A zero lies on the line exactly when the mirror fixes it. | § 1.2 |
| ❤ = ♡ | Every zero of ζ is fixed by the mirror: RH, restated. Open in this work; its equivalence to RH is proved. | § 1.4, § 1.5; `TopimaticsClosure.heart_eq_heart_iff_RH` |
| MAND | For one zero: 1 if the mirror fixes it, 0 otherwise. MAND = 1 − XOR/2, where XOR measures the gap between the zero and its reflection. | § 6.1, § 8.7.d; `mandDiagonal`, `mand_eq_one_sub_xor` |
| blessed | Said of a set of zeros that the mirror all fixes, that is, all on the line. | § 8.7; `fixedPart`, `HandToHandGeneric.step_iff` |
| Emergence Conjecture | At one fixed width S > 0, Σ_ρ G(γ_ρ)² ≥ 0 for every finite real combination G of Gaussians g_S(z − c). Open; equivalent to RH. | § 1.1; `EmergenceConjecture`, `rh_of_emergenceConjecture` |
| act | What the engine produces and seals for one zero: its outcome and its confidence. | Definition 1.2.8 |
| receipt | An act that an independent verifier has recomputed and accepted. If its boxes are correct, it places on the critical line the zero it names. In `check/7z_The_engine/`, the signed file of a trail. | Definition 1.2.8; `accept`, `accept_sound` |
| Hand | One of the three cycles of the diagram: P produces the acts from the primes, C verifies them, E takes up again those refused. At one zero, Definition 1.2.6 also calls Hand the pair of widths that brackets a counterexample. | § 1.2, § 1.4; `HandClosedAt` |
| Alicia | The engine. In § 1.2, its reading of the mirror gives each zero a class of Ĥ⁰, nonzero exactly when the zero is on the line. | § 1.2, § 8.7 |
| AI | An agent that submits finite requests to the engine and receives acts that an independent verifier recomputes. | § 1.1 |
| trail | The ordered log of one prover's acts; it carries only outcomes. | `check/7z_The_engine/README.md` |
| Sure / Maybe, if… / Silence | The engine's three answers, with no score: Sure when a precedent settles the question; "Maybe, if…" with its condition (for a refused claim, the refusal); Silence when there is no precedent. Each act also carries its confidence, the share of its 6 controls that hold. | § 1.2; `check/7z_The_engine/README.md` |
| zero number | n, for the n-th zero γₙ in increasing height, counted with multiplicity. | § 1.2; `check/levels/` |

## Use of AI

<img alt="Each guarantee has its tool. The Lean kernel: every cited declaration, not the written proofs. check/: the computations, replayed except results.md § 5. By hand: that each declaration says what the text says, in the README of each section. The SDK: the engine's receipt, signed and verified by its issuer. Not peer reviewed: a reading by mathematicians; the deposit is built for it. Designed by a human in France. Assembled with AI. The author takes full responsibility for the content." src="paper/figures/en/readme_guarantees.svg" width="100%">

The design is human: the ideas, the architecture of Topimatics, the statements, the choices and the decisions are the author's. The production is assisted from end to end. Claude (Anthropic) was used for drafting and translation, for writing the Lean formalisation and the scripts, for running the certificates and the engine tests, and for the rereadings. Codex (OpenAI) contributed to the experiments, to the Lean checks, to the revision of the manuscripts and to the proofreading. Without these tools, this work would not have been completed. Each guarantee has its tool. The Lean kernel checks every cited Lean declaration, not the written proofs; that each declaration says what the text says is read by hand (see "Scope of the formalisation" above). The public computations can be replayed, except those listed in `results.md` § 5. The author takes full responsibility for the content. This work has not been peer reviewed. The machine checks do not replace a reading by mathematicians, which the deposit is built to allow.

## Cite

Jacquemin, A. (2026). *Presence, Convergence, Emergence: the Riemann hypothesis practised by Risen Learning*. Zenodo. https://doi.org/10.5281/zenodo.24686158. See [`CITATION.cff`](CITATION.cff).

The article, sources and figures in `paper/` and the other root files listed in [`LICENSE`](LICENSE) are under CC BY 4.0. The Lean proof in `proof/` and the scripts, Lean readers and data in `check/` are under Apache-2.0. The DOI identifies the combined deposit. The preferred citation is the article, and the citation file also describes the accompanying software. Background: A. Jacquemin, [What is Risen Learning? On Creation](https://medium.com/@alexjacquemin/what-is-risen-learning-b8634231469e), Medium, 2024.
