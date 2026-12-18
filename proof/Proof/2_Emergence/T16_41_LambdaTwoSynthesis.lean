/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_40_Straddle
import Proof.«5_The_P_cycle».«52_Certified_window».T05_04_AdmissibilityBounds

/-! Synthesis: the final statement of `Λ₂`, and the register of the main statements.

`two_translates_reduced` gathers the three ranges into a single theorem. The Weil form on two
translates of width `S` is nonnegative at all centres and for all coefficients, under:

  * three named hypotheses of `T01_01_Foundation`: `PlattTrudgian`, `TrudgianWindowCount`, `ZeroGap`
    (the explicit formula is proved: `HandChain.explicitFormula_all`);
  * two numerical inequalities for the low range (`hnear`, `hfar`);
  * one numerical inequality per pair of the high range (`hhigh`: the margin of theorem W carried
    over to two translates);
  * for each straddling pair, inequalities between explicit numbers (`hstr`): the lower bound of
    theorem W at the high centre; at the low centre, the lower bound from the verified zeros if
    that centre is in the low range, that of theorem W if it is far from zero
    (`straddle_both_high`, by evenness of `k_S`); the upper bound of the explicit formula at the
    middle.
A straddling pair need not have its low centre in the low range (e.g. `m = 0`, `h = H`); hence
the second case of `hstr`.

No hypothesis concerns the position of the zeros beyond `H`, the archimedean place, or a value
of the smoothed density: apart from the three named hypotheses, everything is an inequality between
numbers. This theorem does not say that these inequalities hold at `S = 217/256`: they are
computed with ball arithmetic outside Lean. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.LambdaTwoSynthesis

open RigidityFull LowRangeAssembly LambdaTwo

variable {ι : Type*}

/-- The lower bound of theorem W at centre `c` (`Fine.theorem_W_fine`). -/
def wLow (S κ c : ℝ) : ℝ :=
  S / (2 * Real.sqrt Real.pi) * (Fine.fine aPsi (erfcB κ) (c - κ * S) - 2 * primeB S)
    - 2 * Real.exp ((1 / 4 - c ^ 2) / S ^ 2)

/-- The sum of the distant weights of the low range. -/
def sNu (ν : ℝ → ℝ) (H S d : ℝ) : ℝ :=
  ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))

/-- The lower bound from the verified zeros at a low centre (`Straddle.k_low_lower`). -/
def kbLow (ν : ℝ → ℝ) (tG H G₀ S d : ℝ) : ℝ :=
  Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2) * (1 - Real.exp (-(2 / S))) ^ 2 / 8
    - 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2) * sNu ν H S d)

/-- The upper bound of `|k|` at the middle, multiplied by the cross factor `e^{−h²/S²}`. -/
def midBound (S m h : ℝ) : ℝ :=
  Real.exp (-(h ^ 2 / S ^ 2))
    * (2 * Real.exp ((1 / 4 - m ^ 2) / S ^ 2)
      + 1 / (2 * Real.pi) * (((2 + EF7.K0) + EF7.K0 * |m|) * Real.sqrt (Real.pi / (1 / S ^ 2))
        + EF7.K0 * S * Real.sqrt (Real.pi / (1 / (2 * S ^ 2))))
      + S / (2 * Real.sqrt Real.pi) * |Real.log Real.pi| + S / Real.sqrt Real.pi * primeB S)

/-- **The straddling regime, both centres high.** When the low centre `m − h` is far from zero
(`|m − h| ≥ 2 + κS`, either sign), `k_S` being even, theorem W bounds `k` below at both
centres. -/
theorem straddle_both_high (Z : Spectrum ι) (hEF : ExplicitFormula Z) {S κ : ℝ} (hS : 0 < S)
    (hκ : 0 < κ) (m h : ℝ) (ha : 2 ≤ m + h - κ * S) (hb : 2 ≤ |m - h| - κ * S)
    (hwa : 0 ≤ wLow S κ (m + h)) (hwb : 0 ≤ wLow S κ |m - h|)
    (hnum : midBound S m h ^ 2 ≤ wLow S κ (m + h) * wLow S κ |m - h|) : Straddle Z S m h := by
  have hka := Fine.theorem_W_fine Z hEF ClauseC.binetBound hS hκ ha
  have hkb := Fine.theorem_W_fine Z hEF ClauseC.binetBound hS hκ hb
  have heven : k Z.γ S |m - h| = k Z.γ S (m - h) := by
    rcases abs_cases (m - h) with ⟨e, -⟩ | ⟨e, -⟩
    · rw [e]
    · rw [e, EmergenceBound.k_even Z hEF hS]
  rw [heven] at hkb
  exact Straddle.straddle_explicit Z hEF hS hwa hwb hka hkb hnum

/-- **`Λ₂`, reduced to numerical inequalities.** Each straddling pair falls under one of two
cases: the low centre in the range of verified zeros (`|m − h| + 2S ≤ H − d`), or far from zero
(`2 ≤ |m − h| − κS`, theorem W at both centres). -/
theorem two_translates_reduced (Z : Spectrum ι) {G ν : ℝ → ℝ} {tG H G₀ S d : ℝ}
    (hZG : ZeroGap Z G tG H) (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (htG : 1 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hS : 0 < S) (hd : S ≤ d) (hdG : tG + 2 * G₀ + 1 ≤ d) (hH : 0 ≤ H)
    (hν0 : ∀ n : ℕ, 0 ≤ ν (H + n))
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (hnear : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2) * sNu ν H S d)
        ≤ Real.exp (-1) * Real.exp (-((tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
            / (2 * S ^ 2 + ((tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2)))
    (hfar : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * H ^ 2 + 1 / 4) / S ^ 2) * sNu ν H S d)
        ≤ Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
            * (1 - Real.exp (-(2 / S))) ^ 2 / 8)
    (c₀ : ℝ)
    (hhigh : ∀ m h : ℝ, 0 ≤ m → 0 < h → c₀ ≤ m - h → High S m h)
    {κ : ℝ} (hκ : 0 < κ)
    (hstr : ∀ m h : ℝ, 0 ≤ m → 0 < h → m - h < c₀ → H - d < m + h →
      2 ≤ m + h - κ * S ∧ 0 ≤ wLow S κ (m + h) ∧
      ((|m - h| + 2 * S ≤ H - d ∧ 0 ≤ kbLow ν tG H G₀ S d
          ∧ midBound S m h ^ 2 ≤ wLow S κ (m + h) * kbLow ν tG H G₀ S d)
        ∨ (2 ≤ |m - h| - κ * S ∧ 0 ≤ wLow S κ |m - h|
          ∧ midBound S m h ^ 2 ≤ wLow S κ (m + h) * wLow S κ |m - h|)))
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z S m h x y := by
  have hEF := HandChain.explicitFormula_all Z
  refine Straddle.two_translates_assembled Z hEF hPT hS
    (fun m h hm hh hmh =>
      LowCentres.low_certificate Z hZG hPT hC htG hG hG₀ hS hd hdG hH hν0 hsum hnear hfar m h hm hh hmh)
    hhigh (fun m h hm hh h1 h2 => ?_) m h x y hh
  obtain ⟨hhaut, hwa, hcase⟩ := hstr m h hm hh h1 h2
  rcases hcase with ⟨hbas, hκb, hnum⟩ | ⟨hb, hwb, hnum⟩
  · exact Straddle.straddle_numeric Z hEF hZG hPT hC htG hG hG₀ hS hd hdG hsum hκ m h
      hhaut hbas hwa hκb hnum
  · exact straddle_both_high Z hEF hS hκ m h hhaut hb hwa hwb hnum

/-- `(1 + 2y) e^{−y} ≤ 5 e^{−y/2}` for `y ≥ 0`. -/
lemma poly_exp_le {y : ℝ} (hy : 0 ≤ y) : (1 + 2 * y) * Real.exp (-y) ≤ 5 * Real.exp (-(y / 2)) := by
  have h1 : y / 2 + 1 ≤ Real.exp (y / 2) := Real.add_one_le_exp (y / 2)
  have he : Real.exp (-y) = Real.exp (-(y / 2)) * Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]; ring_nf
  have hinv : Real.exp (-(y / 2)) * Real.exp (y / 2) = 1 := by rw [← Real.exp_add]; simp
  have hp := Real.exp_pos (-(y / 2))
  have hb : y * Real.exp (-(y / 2)) ≤ 2 := by
    have : y * Real.exp (-(y / 2)) ≤ 2 * (Real.exp (y / 2) * Real.exp (-(y / 2))) := by nlinarith
    rw [mul_comm (Real.exp (y / 2)), hinv] at this; linarith
  have hle : Real.exp (-(y / 2)) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith
  rw [he]
  nlinarith

/-- **The series of distant weights converges**, for `ν = nuTrudgian`. -/
theorem summable_far (H S d : ℝ) (hH : 2 * Real.pi ≤ H) (hS : 0 < S) :
    Summable (fun n : ℕ => nuTrudgian (H + n)
      * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))) := by
  have hpi := Real.pi_gt_three
  have hs2 : 0 < Real.sqrt 2 * S := by positivity
  have hsq : (Real.sqrt 2 * S) ^ 2 = 2 * S ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  have hbase := (nuTrudgian_summable hH 0 d (Real.sqrt 2 * S) hs2).mul_left 5
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hbase
  · have hν := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + n by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    have : 0 ≤ (1 + 2 * (d + n) ^ 2 / S ^ 2) := by positivity
    positivity
  · have hν := nuTrudgian_ge_one (show 2 * Real.pi ≤ H + n by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith)
    set y := (d + n) ^ 2 / S ^ 2 with hy
    have hy0 : 0 ≤ y := by positivity
    have hk := poly_exp_le hy0
    have e1 : 1 + 2 * (d + n) ^ 2 / S ^ 2 = 1 + 2 * y := by rw [hy]; ring
    have e2 : -((d + n) ^ 2) / S ^ 2 = -y := by rw [hy]; ring
    have e3 : (0 - (d + n) ^ 2) / (Real.sqrt 2 * S) ^ 2 = -(y / 2) := by
      rw [hsq, hy]; field_simp; ring
    rw [e1, e2, e3]
    have hν0 : 0 ≤ nuTrudgian (H + n) := by linarith
    calc nuTrudgian (H + n) * ((1 + 2 * y) * Real.exp (-y))
        ≤ nuTrudgian (H + n) * (5 * Real.exp (-(y / 2))) := mul_le_mul_of_nonneg_left hk hν0
      _ = 5 * (nuTrudgian (H + n) * Real.exp (-(y / 2))) := by ring

/-- **`Λ₂` under the published results alone and numerical inequalities.** The named hypotheses
are those of `T01_01_Foundation` at the published height: `PlattTrudgian` at
`H = 3 000 175 332 800` and `TrudgianS`; the zero gap (`ZeroGap`, `t_G = 28`), the window count
(`TrudgianWindowCount`, `ν = nuTrudgian`), `G ≤ 33` beyond 28 and the convergence of the series
are derived from them. The numerical inequalities `hnear`, `hfar`, `hhigh`, `hstr` remain; they
are computed with ball arithmetic at `S = 217/256`, `d = 131`, outside Lean, except `hhigh`, taken from the high-range certificate. -/
theorem two_translates_published (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28)
    {S d : ℝ} (hS : 0 < S) (hd : S ≤ d) (hd95 : 95 ≤ d)
    (hnear : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2)
          * sNu nuTrudgian Published.H S d)
        ≤ Real.exp (-1) * Real.exp (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / S ^ 2)
            / (2 * S ^ 2 + ((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2)))
    (hfar : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * Published.H ^ 2 + 1 / 4) / S ^ 2)
          * sNu nuTrudgian Published.H S d)
        ≤ Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / S ^ 2)
            * (1 - Real.exp (-(2 / S))) ^ 2 / 8)
    (c₀ : ℝ)
    (hhigh : ∀ m h : ℝ, 0 ≤ m → 0 < h → c₀ ≤ m - h → High S m h)
    {κ : ℝ} (hκ : 0 < κ)
    (hstr : ∀ m h : ℝ, 0 ≤ m → 0 < h → m - h < c₀ → Published.H - d < m + h →
      2 ≤ m + h - κ * S ∧ 0 ≤ wLow S κ (m + h) ∧
      ((|m - h| + 2 * S ≤ Published.H - d ∧ 0 ≤ kbLow nuTrudgian 28 Published.H 33 S d
          ∧ midBound S m h ^ 2 ≤ wLow S κ (m + h) * kbLow nuTrudgian 28 Published.H 33 S d)
        ∨ (2 ≤ |m - h| - κ * S ∧ 0 ≤ wLow S κ |m - h|
          ∧ midBound S m h ^ 2 ≤ wLow S κ (m + h) * wLow S κ |m - h|)))
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z S m h x y := by
  have hpi := Real.pi_lt_d2
  have hH : Published.H = 3000175332800 := LambdaHyp.H_eq
  have hH2 : 2 * Real.pi ≤ Published.H := by rw [hH]; linarith
  have h2pi : 2 * Real.pi < 28 := ThetaGap.two_pi_lt
  have hZG := LambdaHyp.gap_rs Z hTS Published.H
  have hC := TrudgianWindow.trudgianWindowCount_rs Z (H := Published.H) hTS le_rfl (by rw [hH]; norm_num)
  have hG : ∀ t, 28 ≤ t → EmergenceBound.trudG t ≤ 33 := fun t ht =>
    (EmergenceBound.trudG_antitone h2pi (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht).trans
      ThetaGap.trudG_28_le
  have hν0 : ∀ n : ℕ, 0 ≤ nuTrudgian (Published.H + n) := fun n => by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [nuTrudgian_ge_one (show 2 * Real.pi ≤ Published.H + n by linarith)]
  exact two_translates_reduced Z hZG hPT hC (by norm_num) hG (by norm_num) hS hd
    (by linarith) (by linarith) hν0 (summable_far Published.H S d hH2 hS) hnear hfar c₀ hhigh hκ
    hstr m h x y hh

end Topimatic.LambdaTwoSynthesis

