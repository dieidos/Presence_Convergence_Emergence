# Named hypotheses

Every hypothesis of the proof is stated in Lean as a `structure … : Prop` or a `def … : Prop`, and is passed to the theorems that need it as an explicit argument. None is an axiom: no `axiom` is declared in `Proof/`. The 30 head declarations (`../check/9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/CheckHeadAxioms.lean`) and the 1 715 declarations (1 671 theorems and 44 definitions) printed by `../check/_tools/lean/CheckAllAxioms_<chapter>.lean` (one file per chapter of `Proof/`; list in `CheckAllAxioms.names.txt`) depend only on `propext`, `Classical.choice` and `Quot.sound`, on a part of them, or on none.

The table gives, for each hypothesis:
- its statement in words;
- its published source;
- its status: proved in Lean (for ζ or in general), published result used as a hypothesis, or open;
- where it is declared;
- what a reader should check against the source.

A hypothesis that is proved in Lean no longer restricts any statement: the theorems that carry it hold without it, once the proof is passed as argument.

Paths are relative to `proof/`; line numbers are those of the published files.

## Proved in Lean

| Name | Statement | Source | Proof in Lean | Declared |
|---|---|---|---|---|
| `ExplicitFormula Z` | Weil's explicit formula for the Gaussian translates: the prime series converges and `k_S(c)` = pole term + archimedean term − `(S/2√π) log π` − `(S/√π)` × prime sum | Weil, *Sur les « formules explicites » de la théorie des nombres premiers*, Comm. Sém. Math. Univ. Lund (1952) | for ζ: `explicitFormula_zeta`, `Proof/6_The_C_cycle/64_Collective_reception/A12_11_ZetaExplicitFormula.lean:262` | `Proof/1_Framework/T01_01_Foundation.lean:2320` |
| `BinetBound` | for `y ≥ 1`, `log y − 1/(2y) ≤ Re ψ(¼ + iy) ≤ log(1 + y) + 1` | Binet's formula for the digamma function (classical) | `ClauseC.binetBound`, `Proof/5_The_P_cycle/54_Almost_all_centres/A04_01_AnalyticBounds.lean:680` | `Proof/1_Framework/T01_01_Foundation.lean:2435` |
| `KroneckerTheorem` | Kronecker's theorem, continuous form | Kronecker (1884); Hardy–Wright, *An Introduction to the Theory of Numbers*, Thm 444 | `ClassicalCounts.kronecker_theorem`, `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_04_ClassicalCounts.lean:195` | `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_01_PropositionN.lean:136` |
| `ZerosUnbounded Z` | ζ has zeros of arbitrarily high ordinate | Hadamard (1893); von Mangoldt (1895) | `zerosUnbounded`, `Proof/1_Framework/T01_04_UnboundedZeros.lean:529` | `Proof/4_Entry_before_P/42_Density_and_rigidity/T03_02_Density.lean:364` |
| `ThetaIncrement ϑ E G tG H` | `ϑ(T + G) − ϑ(T) > π(E(T) + E(T + G))` for every `T` with `tG ≤ T` and `T + G(T) ≤ H` | the article's gap lemma | for the Riemann–Siegel `ϑ`, Trudgian's `E`, the article's `G`, from `tG = 28` and every `H`: `thetaIncrement_rs`, `Proof/2_Emergence/T16_08_ZeroGap.lean:598` | `Proof/1_Framework/T01_01_Foundation.lean:3896` |
| `thmA_SpectrumSymmetric Z` | `γ ↦ −γ` (i.e. `ρ ↦ 1 − ρ`) is realised by a bijection of the index set, so multiplicities are preserved | the functional equation `ξ(s) = ξ(1 − s)` (Riemann, 1859) | for every `Spectrum`: `PresenceCount.spectrum_symmetric`, `Proof/7_The_E_cycle/71_Presence/A07_03_ZeroCount.lean:151` | `Proof/7_The_E_cycle/71_Presence/A07_02_GlobalCount.lean:440` |
| `ArchBound A κ` | the archimedean half of Theorem W | Binet's formula | `archBound_of_binet`, `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_01_PropositionN.lean:1078` | `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_01_PropositionN.lean:807` |
| `BinSound` (`CheckedCutAt.Sound` of the cut read by `receiveBin`) | at the scale `2^k` declared by the piece, its enclosure `piSpan` contains `1/(2π)`, and each box contains the values of `(s − 1)ζ(s)` and of its derivative on its panel | the box test of the article, computed on the bytes alone (`VerifyBoxesBin`) | for every piece on which `VerifyBoxesBin` passes: `BoxCheck.verifyBoxesBin_sound`, `Proof/6_The_C_cycle/60_Second_Hand/A10_42_BoxSlicedTest.lean:310`; for the pieces of the derivative, `verifyBoxesDeriv_sound` (l. 318); with the theorem of receipts, `rh_of_verified_boxes` (l. 345): coverage by such pieces implies RH | `Proof/6_The_C_cycle/60_Second_Hand/A10_27_ReceiptsVisibleSoundness.lean:41`; `Proof/6_The_C_cycle/60_Second_Hand/A10_19_ScaledVerifier.lean:106` |
| `SignCertificate' S0W H` | for the index `S0W` of Theorem W and every centre `c ≥ H ≥ 10³`: `0 < S0W(c) ≤ 6` and the bracket `Φ` beats the poles there | Theorem W; Lemma W″ | for every `c ≥ 10³`, with no certificate: `SignW.signCertificate_W`, `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_08_WidthSign.lean:221`; hence `S0W` is an index above `max(10³, H(6))` under `ExplicitFormula` alone: `SignW.index_W_root` (l. 233) | `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_07_SmallWidthDomain.lean:322` |

## Derived in Lean from a published result

| Name | Statement | Derived from | Declared |
|---|---|---|---|
| `ZeroGap Z G tG H` | every interval `[T, T + G(T)]`, `tG ≤ T`, `T + G(T) ≤ H`, contains the height of a zero | `TrudgianS` and `ThetaIncrement`: `gap_rs`, `Proof/5_The_P_cycle/52_Certified_window/T05_04_AdmissibilityBounds.lean:230` | `Proof/1_Framework/T01_01_Foundation.lean:3878` |
| `LowZeros Z H γ₁ t₀` | certified low zeros: heights `z₀, …, z_m` (not required to increase), each within `η` of a zero with `|Re γ| ≤ H`, `z₀ ≤ γ₁ − η`, consecutive differences `z_{j+1} − z_j ≤ 2(γ₁ − η)`, and `t₀ ≤ z_m + γ₁ − η` | `TrudgianS`, for `H ≥ 62`, `γ₁ ≥ 62` and `t₀ = 28 + G(28)/2`: `lowZeros_of_gap`, `Proof/5_The_P_cycle/52_Certified_window/T05_04_AdmissibilityBounds.lean:504`. Theorem V with `LowZeros` and `ThetaIncrement` so discharged: `WindowHyp.theoremV_noLow`, `Proof/5_The_P_cycle/52_Certified_window/T05_10_TheoremVFewerHypotheses.lean:29` | `Proof/1_Framework/T01_01_Foundation.lean:3930` |
| `TrudgianWindowCount Z ν H` | for `t ≥ H`, at most `ν(t)` zeros (with multiplicity) have height in `[t, t + 1]`, and likewise in `[−t − 1, −t]`; `ν = nuTrudgian` | `TrudgianS`, for the Riemann–Siegel `ϑ`, Trudgian's `E`, `tG ≥ 28` and `H ≥ tG + 1`: `trudgianWindowCount_rs`, `Proof/5_The_P_cycle/52_Certified_window/T05_03_TrudgianCounts.lean:206` | `Proof/1_Framework/T01_01_Foundation.lean:3288` |
| `TrudgianCount γ a b D A` | on the ordinate range `[a, b]`, every window `[α, β]` holds at most `D(β − α) + A` zeros, counted with multiplicity | `TrudgianS`, for the Riemann–Siegel `ϑ`, with `0 < ε₀`, `ε₀ < a`, `tG + ε₀ ≤ a`, `2π ≤ b`, `slopeD b · ε₀ ≤ 1` and `E ≤ Em` on `[a − ε₀, b]`, `D = slopeD b`, `A = 2Em + 1`: `trudgianCount_rs`, `Proof/7_The_E_cycle/71_Presence/T13_03_WindowCounts.lean:22` | `Proof/1_Framework/T01_01_Foundation.lean:2976` |
| `SlabCount γ c Y N` | around the centre `c`, the slab of distances `[Y + j, Y + j + 1)` holds at most `N j` zeros, on both sides | `TrudgianCount` on each slice, right and left: `slabCount_of_windows`, `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_04_ClassicalCounts.lean:355` | `Proof/1_Framework/T01_01_Foundation.lean:2983` |

## Published results used as hypotheses

| Name | Statement in Lean | Source | Points to check against the source | Declared |
|---|---|---|---|---|
| `PlattTrudgian Z H` | every zero with `|Re γ| ≤ H` has `Im γ = 0`, i.e. lies on the critical line; instantiated at `H = 3 000 175 332 800` | D. Platt, T. Trudgian, *The Riemann hypothesis is true up to 3·10¹²*, Bull. London Math. Soc. 53 (2021), Theorem 1 | the height convention (`γ = −i(ρ − ½)`, so `Re γ` is the ordinate `t`); the exact value of `H`; that the result covers every zero up to `H`, with multiplicity | `Proof/1_Framework/T01_01_Foundation.lean:3281` |
| `TrudgianS Z ϑ E tG` | `|N(T) − 1 − ϑ(T)/π| ≤ E(T)` for `T ≥ tG`, with `N(T) = #{zeros, 0 < t ≤ T}` counted with multiplicity | T. Trudgian, *An improved upper bound for the argument of the Riemann zeta-function on the critical line II*, J. Number Theory 134 (2014), Theorem 1: `|S(T)| ≤ 0.112 log T + 0.278 log log T + 2.510` for `T ≥ e` | the sign and the « 1 » in `N(T) = ϑ(T)/π + 1 + S(T)`; the convention for `N(T)` at an ordinate (`≤ T` here); the domain (`T ≥ e` in the source, `T ≥ tG` here); `ϑ` = Riemann–Siegel theta (`rsTheta`), `E` = `trudE` | `Proof/1_Framework/T01_01_Foundation.lean:3889` |
| `WeightedHilbert C` | `|Σ_{m≠n} a_m b̄_n/(λ_m − λ_n)| ≤ C (Σ|a_n|²/δ_n)^{1/2} (Σ|b_n|²/δ_n)^{1/2}` for `0 < δ_n ≤ |λ_m − λ_n|` | H. L. Montgomery, R. C. Vaughan, *Hilbert's inequality*, J. London Math. Soc. (2) 8 (1974), Theorem 1 (`C = 3π/2`); E. Preissmann, Enseign. Math. 30 (1984) | the definition of `δ_n`; the constant used at each call; the exclusion `m ≠ n` | `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_01_PropositionN.lean:460` |
| `WeightedHilbertQ C` | the same inequality as published: the quadratic form, one sequence. The bilinear `WeightedHilbert` follows from it: `weightedHilbert_of_quadratic`, `Proof/5_The_P_cycle/54_Almost_all_centres/A04_01_AnalyticBounds.lean:1429` | Montgomery–Vaughan (1974), Theorem 1; Preissmann (1984) | the constant (`C1Pre` at the call in `T06_01_ExceptionalMeasure.lean`); the definition of `δ_n` | `Proof/5_The_P_cycle/54_Almost_all_centres/A04_01_AnalyticBounds.lean:1300` |
| `TrudgianSOffOrdinates Z ϑ E tG` | Trudgian's bound at the `T` that are not the ordinate of a zero, where `S(T)` needs no convention. `TrudgianS` follows from it, from the published range `T ≥ e`: `trudgianS_28_of_offOrdinates`, `Proof/5_The_P_cycle/52_Certified_window/T05_07_PublishedSources.lean:213` | Trudgian (2014), Theorem 1 | as for `TrudgianS` | `Proof/5_The_P_cycle/52_Certified_window/T05_07_PublishedSources.lean:145` |
| `PrimeNumberTheorem` | `ψ(x)/x → 1`, with Mathlib's `Chebyshev.psi` | Hadamard (1896); de la Vallée Poussin (1896) | the form `ψ(x) ∼ x` only; not in Mathlib v4.29 | `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_01_PropositionN.lean:256` |
| `HasseDegree a q deg` | for an elliptic curve over `𝔽_q` of trace `a`, `deg(m − nφ) = Q(m, n) ≥ 0` | Hasse (1933); Silverman, *The Arithmetic of Elliptic Curves*, III.6.2 and V.1.1 | `Q(m, n) = m² − a m n + q n²`; it concerns the genus-one model, not ζ; the file shows it is not vacuous (an `example` at `a = 1`, `q = 2`) | `Proof/1_Framework/T01_03_GenusOneModel.lean:140` |

## Open

| Name | Statement | Status | Declared |
|---|---|---|---|
| `SignCertificate S₀ H` | for every centre `c ≥ H`, the width `S₀(c)` lies in `[0.03, 6]` and the bracket `Φ` beats the poles there | the hypothesis of `index_W_cran`, for an index `S₀` other than that of Theorem W. The index `S0W` of Theorem W does not satisfy it at large `c`: `S0W(c) → 0` under the prime number theorem (`S0W_index`, `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_09_ExactNotch.lean:212`); it satisfies `SignCertificate'` instead, which is proved (table "Proved in Lean"). The hypothesis is not vacuous: the constant index `6` satisfies it above `10³` (`signCertificate_constant_six`, `Proof/5_The_P_cycle/51_Barrier_for_upper_bounds/T04_15_SignCertificateWitness.lean:19`) | `Proof/2_Emergence/T16_05_VariableNotch.lean:176` |
| `BandPositivity γ H` | the smoothed density is `≥ 0` at every centre `|c| ≥ H` and every width `S ≥ 2√R_ζ(|c|)`; above `S₀(|c|)` it is Theorem W, the new part is the band `[2√R_ζ, S₀)` | open; implied by RH (`band_of_implIII`, above `10³`). Under it and `PrimeNumberTheorem`, the Hand closes at every notch `δ > 0` above a height that depends on `δ` (`hand_closed_of_band`, `Proof/7_The_E_cycle/72_Alicias_Hand/T15_39_BandPositivity.lean:112`); with `S2BGoldenCert` and `S0At5e8Cert`, at the notch `1/φ² = (3 − √5)/2` above `5·10⁸` (`golden_notch_of_certs`, l. 250). On widths only: no zero is excluded | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_39_BandPositivity.lean:106` |
| `ThumbCostBelowMargin μ δ R` | the margin `μ` of the new pivot without the pair exceeds the cost of the pair on the thumb side at one spacing: `2 exp((δ² − (2πR)²)/(8Rδ)) < μ` | open; under it the new pivot of a one-term slice stays positive (`pivot_survives_thumb`, `Proof/7_The_E_cycle/72_Alicias_Hand/T15_40_PairWeight.lean:451`) | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_40_PairWeight.lean:444` |

## Certificates computed outside Lean

These record the output of a ball computation. Lean proves what follows from them; it does not run the computation.

| Name | Statement | Declared |
|---|---|---|
| `WidthCertificate Z S κ c₀` | the certified numbers behind the width `S_W`: the bracket at `c₀`, and the output of Theorem V at `σ = S` | `Proof/2_Emergence/T16_03_CertifiedBounds.lean:196` |
| `SlicedCertificate Z S κ c₀ C` | the certified numbers behind the width `S_N`: every centre of `[c₀, C]` lies in a slice where a finite set of primes saves more than the deficit; the completeness of the enumeration is inside the hypothesis | `Proof/2_Emergence/T16_03_CertifiedBounds.lean:220` |
| `HandClauses.WindowCertificate H L S* S_top` | the window certificate of Theorem 5.2.c, on a bounded range of widths | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_05_ExclusionAndVoid.lean:739` |
| `TenZeros` | a hypothesis on ζ: for each `k`, a zero on the critical line within `1/200` of the centre `centres10 k`; the definition does not say that these are the first ten zeros (between `14.1` and `49.9`); used by `dense_block_ten_pos`, `Proof/7_The_E_cycle/74_Band_squares/T12_14_TenBlockPositive.lean:67` | `Proof/7_The_E_cycle/74_Band_squares/T12_09_TenBlock.lean:33` |
| `S2BCert` | `S² B(S) > 2` for every `S ∈ (0, 2.9]`, in balls at 128 bits; no hypothesis on the zeros. Used by `delta_n_gt_half`, `band_nonempty`, `zeta_band_hollow` | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_38_HandFromPrimes.lean:98` |
| `S0At1000Cert` | `S₀(10³) ≤ 1.05`, from `Φ(21/20, 10³) ≥ 0.00745` in balls at 128 bits | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_38_HandFromPrimes.lean:102` |
| `S2BGoldenCert` | `S² B(S) > φ⁴/2` for every `S ∈ (0, 0.61499]`, in balls at 128 bits; no hypothesis on the zeros. Used by `sqrtR_lt_golden_mul_S0W`, `golden_notch_of_certs` | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_39_BandPositivity.lean:157` |
| `S0At5e8Cert` | `S₀(5·10⁸) ≤ 0.61499`, from `Φ(0.61499, 5·10⁸) ≥ 0.001258` in balls at 128 bits | `Proof/7_The_E_cycle/72_Alicias_Hand/T15_39_BandPositivity.lean:161` |

## Hypotheses passed as plain arguments

Some statements carry a hypothesis that is not a named structure. Each one is stated next to the theorem that uses it:
- `hattained`, in `convergence` (Theorem T (ii)): the largest defect is attained;
- `sound` and `coverage`, in `rh_of_engine_receipts`: the theorem of receipts is a specification;
- `CheckedCut.Sound`, the soundness of the boxes, inside the acceptance of a receipt read from text at the fixed scale (`receive`); `CheckedCutAt.Sound`, the soundness of the boxes and of the enclosure of `1/(2π)`, at the scale declared by the piece (`receiveScaled`, `receiveBin`); for a binary piece that passes `VerifyBoxesBin`, it is proved (`BinSound`, table "Proved in Lean");
- `hbelow`, in `rh_iff_property` and the eight `rh_iff` it gathers (`Proof/9_Conclusion/008_Topimatics.lean:128`): the zeros of height `|Re γ| < H` lie on the critical line; empty for `H ≤ 0`; for ζ, `PlattTrudgian` gives it for `H = 3 000 175 332 800`.
- `hhigh`, in `lambda2_published` (`Proof/2_Emergence/T16_44_NumericsStraddle.lean:293`): `High (217/256) m h` for every pair of centres of the high range (`m − h ≥ c0 = 2 880 168 319 488`); it is not discharged, and the conclusion holds under it.

The other `Prop`-valued structures of the files (`FixLike`, `SpanFacts`, `RectIntegrable`, `TermB.Sound`, and the rounding predicates `Tame`, `HeadTame`, `TermTame`, `PiTame`, `SideTame`) are predicates used inside proofs, not hypotheses on ζ.
