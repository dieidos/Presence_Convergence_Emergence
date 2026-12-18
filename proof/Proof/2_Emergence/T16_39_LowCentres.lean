/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_38_LowNearField

/-! The low range of `Λ₂` for every midpoint `m ≥ 0`, including centres below `t_G` and negative
centres.

`LowNearField` handles centres above `t_G`, where the gap lemma gives a verified zero near each
centre. Here the two zeros are taken wherever they are:
  * near a centre `b ≥ t_G`: a zero in `[b, b + G₀]`;
  * near a centre `|b| < t_G`: the first zero above `t_G`, or its opposite;
  * near a centre `b ≤ −t_G`: the opposite of a zero in `[−b, −b + G₀]` (`Spectrum.neg`).
Only the distance enters the margins; it is at most `2 t_G + G₀` and `t_G + 2 G₀ + 1`.

  * `zero_above`, `zero_below`: a verified zero near every centre, positive or negative.
  * `far_zeros`, `low_far_margin`: two verified zeros for every distant pair, and the numerical
    margin `(μ_R − ε(h)) · N ≤ form`.
  * `low_certificate`: for every midpoint `m ≥ 0` and every `h > 0` with `m + h ≤ H − d`, one of
    the two low regimes holds, under two explicit numerical inequalities.

With parity (`LambdaTwo.kform_neg`), the low range is thus fully covered.
Not in this file: the high range, the straddling regime, and the two numerical inequalities. -/

noncomputable section

open Matrix Classical Complex

namespace Topimatic.LowCentres

open RigidityFull LowRangeAssembly LambdaTwo FarZeros LowNearField

variable {ι : Type*}

/-- A verified zero in `[T, T + G₀]`. -/
theorem zero_above (Z : Spectrum ι) {G : ℝ → ℝ} {tG H G₀ T : ℝ} (hZG : ZeroGap Z G tG H)
    (hPT : PlattTrudgian Z H) (htG : 0 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀)
    (hT : tG ≤ T) (hTH : T + G₀ ≤ H) :
    ∃ (i : ι) (γ : ℝ), Z.γ i = (γ : ℂ) ∧ T ≤ γ ∧ γ ≤ T + G₀ := by
  obtain ⟨i, a1, a2⟩ := hZG.gap T hT (by linarith [hG T hT])
  have b1 : (Z.γ i).re ≤ T + G₀ := a2.trans (by linarith [hG T hT])
  have him := hPT.real i (by rw [abs_of_nonneg (by linarith)]; linarith)
  exact ⟨i, (Z.γ i).re, Complex.ext (by simp) (by simp [him]), a1, b1⟩

/-- Its opposite, in `[−T − G₀, −T]`. -/
theorem zero_below (Z : Spectrum ι) {G : ℝ → ℝ} {tG H G₀ T : ℝ} (hZG : ZeroGap Z G tG H)
    (hPT : PlattTrudgian Z H) (htG : 0 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀)
    (hT : tG ≤ T) (hTH : T + G₀ ≤ H) :
    ∃ (i : ι) (γ : ℝ), Z.γ i = (γ : ℂ) ∧ -T - G₀ ≤ γ ∧ γ ≤ -T := by
  obtain ⟨i, γ, hγ, a1, a2⟩ := zero_above Z hZG hPT htG hG hT hTH
  obtain ⟨j, hj⟩ := Z.neg i
  refine ⟨j, -γ, ?_, by linarith, by linarith⟩
  rw [hj, hγ]; push_cast; rfl

/-- **Two verified zeros for a distant pair**, whatever the lower centre. -/
theorem far_zeros (Z : Spectrum ι) {G : ℝ → ℝ} {tG H G₀ d : ℝ}
    (hZG : ZeroGap Z G tG H) (hPT : PlattTrudgian Z H)
    (htG : 1 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hdG : tG + 2 * G₀ + 1 ≤ d) (m h : ℝ) (hm : 0 ≤ m) (hh : 0 < h) (hmh : m + h ≤ H - d) :
    ∃ (i₁ i₂ : ι) (γ₁ γ₂ : ℝ), i₁ ≠ i₂ ∧ Z.γ i₁ = (γ₁ : ℂ) ∧ Z.γ i₂ = (γ₂ : ℂ) ∧ γ₁ + 1 ≤ γ₂
      ∧ (γ₁ - (m - h)) ^ 2 + (γ₂ - (m + h)) ^ 2
          ≤ (2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2 := by
  have htG0 : 0 ≤ tG := by linarith
  have hb : ∃ (i : ι) (γ : ℝ), Z.γ i = (γ : ℂ)
      ∧ (tG ≤ γ ∨ γ ≤ -tG) ∧ |γ - (m - h)| ≤ 2 * tG + G₀
      ∧ (tG ≤ γ → tG ≤ m - h ∧ γ ≤ m - h + G₀) := by
    rcases le_or_gt tG (m - h) with h1 | h1
    · obtain ⟨i, γ, e, a1, a2⟩ := zero_above Z hZG hPT htG0 hG h1 (by linarith)
      exact ⟨i, γ, e, Or.inl (by linarith), by rw [abs_le]; constructor <;> linarith,
        fun _ => ⟨h1, a2⟩⟩
    · rcases le_or_gt (m - h) (-tG) with h2 | h2
      · obtain ⟨i, γ, e, a1, a2⟩ :=
          zero_below Z hZG hPT htG0 hG (T := -(m - h)) (by linarith) (by linarith)
        exact ⟨i, γ, e, Or.inr (by linarith), by rw [abs_le]; constructor <;> linarith,
          fun hc => absurd hc (by linarith)⟩
      · obtain ⟨i, γ, e, a1, a2⟩ :=
          zero_below Z hZG hPT htG0 hG (T := tG) le_rfl (by linarith)
        exact ⟨i, γ, e, Or.inr (by linarith), by rw [abs_le]; constructor <;> linarith,
          fun hc => absurd hc (by linarith)⟩
  obtain ⟨i₁, γ₁, e₁, hside, hd₁, hpos⟩ := hb
  set T' : ℝ := max (max (m + h) tG) (γ₁ + 1) with hT'
  have hT'1 : m + h ≤ T' := (le_max_left _ _).trans (le_max_left _ _)
  have hT'2 : tG ≤ T' := (le_max_right _ _).trans (le_max_left _ _)
  have hT'3 : γ₁ + 1 ≤ T' := le_max_right _ _
  have hT'up : T' ≤ m + h + tG + G₀ + 1 := by
    refine max_le (max_le (by linarith) (by linarith)) ?_
    rcases hside with hs | hs
    · have := (hpos hs).2; linarith
    · linarith
  obtain ⟨i₂, γ₂, e₂, b1, b2⟩ := zero_above Z hZG hPT htG0 hG hT'2 (by linarith)
  have hne : i₁ ≠ i₂ := by
    intro e
    rw [e, e₂] at e₁
    have : γ₂ = γ₁ := by exact_mod_cast e₁
    linarith
  have hv₂ : |γ₂ - (m + h)| ≤ tG + 2 * G₀ + 1 := by
    rw [abs_le]; constructor <;> linarith
  refine ⟨i₁, i₂, γ₁, γ₂, hne, e₁, e₂, by linarith, ?_⟩
  have s1 := sq_le_sq' (abs_le.mp hd₁).1 (abs_le.mp hd₁).2
  have s2 := sq_le_sq' (abs_le.mp hv₂).1 (abs_le.mp hv₂).2
  linarith

/-- **The numerical low-range margin.** For a distant pair (`h ≥ S`):
`(μ_R − ε(h)) · N ≤ form`, where `μ_R` is the two-verified-zero margin and `ε(h)` the far weight. -/
theorem low_far_margin (Z : Spectrum ι) {G ν : ℝ → ℝ} {tG H G₀ S d : ℝ}
    (hZG : ZeroGap Z G tG H) (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (htG : 1 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hS : 0 < S) (hd : S ≤ d) (hdG : tG + 2 * G₀ + 1 ≤ d)
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (m h : ℝ) (hm : 0 ≤ m) (hSh : S ≤ h) (hmh : m + h ≤ H - d) (x y : ℝ) :
    (Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
          * (1 - Real.exp (-(2 / S))) ^ 2 / 8
        - 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * h ^ 2 + 1 / 4) / S ^ 2)
            * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
        * Nf S h x y ≤ kform Z S m h x y := by
  have hh : 0 < h := hS.trans_le hSh
  have hcen : |m| + h ≤ H - d := by rw [abs_of_nonneg hm]; exact hmh
  obtain ⟨i₁, i₂, γ₁, γ₂, hne, e₁, e₂, hgap, hq⟩ :=
    far_zeros Z hZG hPT htG hG hG₀ hdG m h hm hh hmh
  have key := low_range_two Z hPT hS m h x y i₁ i₂ hne γ₁ γ₂ e₁ e₂
    (far_sum_trudgian Z hC hS hh.le hd hcen hsum x y)
  rw [quad_eq_kform Z hS hh] at key
  have hμ := mu_far_lower (m := m) hS hSh hgap hq
  have hN := Nf_nonneg S h x y hS
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hN) key
  linarith

/-- **The low range, all midpoints `m ≥ 0`.** In `hnear` and `hfar`, the sums of squares
`(tG + G₀)² + (tG + 2G₀ + 1)²` and `(2tG + G₀)² + (tG + 2G₀ + 1)²` bound the squared distances of
the two zeros to the centres, in each regime. -/
theorem low_certificate (Z : Spectrum ι) {G ν : ℝ → ℝ} {tG H G₀ S d : ℝ}
    (hZG : ZeroGap Z G tG H) (hPT : PlattTrudgian Z H) (hC : TrudgianWindowCount Z ν H)
    (htG : 1 ≤ tG) (hG : ∀ t, tG ≤ t → G t ≤ G₀) (hG₀ : 0 ≤ G₀)
    (hS : 0 < S) (hd : S ≤ d) (hdG : tG + 2 * G₀ + 1 ≤ d) (hH : 0 ≤ H)
    (hν0 : ∀ n : ℕ, 0 ≤ ν (H + n))
    (hsum : Summable (fun n : ℕ => ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2))))
    (hnear : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * S ^ 2 + 1 / 4) / S ^ 2)
          * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))
        ≤ Real.exp (-1) * Real.exp (-((tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
            / (2 * S ^ 2 + ((tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2)))
    (hfar : 4 * (8 * Real.exp (1 / (4 * S ^ 2)) * (1 + (2 * H ^ 2 + 1 / 4) / S ^ 2)
          * ∑' n : ℕ, ν (H + n) * ((1 + 2 * (d + n) ^ 2 / S ^ 2) * Real.exp (-((d + n) ^ 2) / S ^ 2)))
        ≤ Real.exp (-((2 * tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2) / S ^ 2)
            * (1 - Real.exp (-(2 / S))) ^ 2 / 8)
    (m h : ℝ) (hm : 0 ≤ m) (hh : 0 < h) (hmh : m + h ≤ H - d) :
    LowFar Z S H m h ∨ LowNear Z S H m h := by
  have htG0 : 0 ≤ tG := by linarith
  have hcen : |m| + h ≤ H - d := by rw [abs_of_nonneg hm]; exact hmh
  rcases le_total S h with hSh | hhS
  · left
    obtain ⟨i₁, i₂, γ₁, γ₂, hne, e₁, e₂, hgap, hq⟩ :=
      far_zeros Z hZG hPT htG hG hG₀ hdG m h hm hh hmh
    exact lowFar_of_two_zeros Z hC hS hSh hd hcen hH hν0 hsum hne e₁ e₂ hgap hq hfar
  · right
    set T : ℝ := max m tG with hT
    have hT1 : m ≤ T := le_max_left _ _
    have hT2 : tG ≤ T := le_max_right _ _
    have hTup : T ≤ m + tG := max_le (by linarith) (by linarith)
    obtain ⟨i₁, i₂, γ₁, γ₂, hne, e₁, e₂, a1, a2, a3, a4⟩ :=
      two_zeros_of_gap Z hZG hPT htG0 hG hG₀ hT2 (by linarith)
    have hgap : 1 ≤ (γ₂ - γ₁) ^ 2 := by nlinarith
    have hu₁ : |γ₁ - m| ≤ tG + G₀ := by rw [abs_le]; constructor <;> linarith
    have hu₂ : |γ₂ - m| ≤ tG + 2 * G₀ + 1 := by rw [abs_le]; constructor <;> linarith
    have hq : (γ₁ - m) ^ 2 + (γ₂ - m) ^ 2 ≤ (tG + G₀) ^ 2 + (tG + 2 * G₀ + 1) ^ 2 := by
      have s1 := sq_le_sq' (abs_le.mp hu₁).1 (abs_le.mp hu₁).2
      have s2 := sq_le_sq' (abs_le.mp hu₂).1 (abs_le.mp hu₂).2
      linarith
    exact lowNear_of_two_zeros Z hC hS hh hhS hd hcen hν0 hsum hne e₁ e₂ hgap hq hnear

end Topimatic.LowCentres

