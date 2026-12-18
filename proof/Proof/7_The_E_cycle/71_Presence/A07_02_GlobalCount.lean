/- Principal attachment: A7; location: Proof.
Used by the 33 anchors: A7, T1, T13, T7.
Role: support of A7, imported by its link A07_04_Link. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# Theorem A (global count)

These declarations were in `T01_01_Foundation`; no other declaration of T01_01 uses them.
-/

open Complex TopologicalSpace

noncomputable section

namespace Topimatic

variable {ι : Type*}

/-! ## Theorem A (global count) -/

section Final4

section ThmA

/-! # Theorem A (Presence, global count), local part -/

/-- `G_S(w) = e^{−w²/S²}` (the paper's `G_S = g_S²`). -/
def thmA_G (S : ℝ) (w : ℂ) : ℂ := Complex.exp (-(w ^ 2) / (S : ℂ) ^ 2)

/-- Lattice centres `a + n h`. -/
def thmA_cen (a h : ℝ) (n : ℤ) : ℝ := a + n * h

/-- The term of the lattice `a + (S/2)ℤ` at the point `z`. -/
def thmA_Gn (S a : ℝ) (z : ℂ) (n : ℤ) : ℂ := thmA_G S (z - thmA_cen a (S / 2) n)

/-- `ε_S = 3 e^{−4π² + 2π/S}` (Lemma A.1). -/
def thmA_eps (S : ℝ) : ℝ := 3 * Real.exp (-4 * Real.pi ^ 2 + 2 * Real.pi / S)

/-- `τ_S(L) = e^{(1/4 − L²)/S²}/(√π (1 − e^{−L/S}))`. -/
def thmA_tau (S L : ℝ) : ℝ :=
  Real.exp ((1 / 4 - L ^ 2) / S ^ 2) / (Real.sqrt Real.pi * (1 - Real.exp (-L / S)))

/-- `ω(z) = (1/2√π) Σ_{c ∈ C} G_S(z − c)`, for the centres `a + (S/2) n`, `n ∈ C`. -/
def thmA_omega (S a : ℝ) (C : Finset ℤ) (z : ℂ) : ℂ :=
  ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ∑ n ∈ C, thmA_Gn S a z n

/-- One-sided lattice Gaussian sums (right side: centres `≥ u + D`). -/
def thmA_fr (S h D u a : ℝ) (n : ℤ) : ℝ :=
  if u + D ≤ thmA_cen a h n then Real.exp (-((u - thmA_cen a h n) ^ 2) / S ^ 2) else 0

/-- One-sided lattice Gaussian sums (left side: centres `≤ u − D`). -/
def thmA_fl (S h D u a : ℝ) (n : ℤ) : ℝ :=
  if thmA_cen a h n ≤ u - D then Real.exp (-((u - thmA_cen a h n) ^ 2) / S ^ 2) else 0

lemma thmA_fr_nonneg (S h D u a : ℝ) (n : ℤ) : 0 ≤ thmA_fr S h D u a n := by
  unfold thmA_fr; split_ifs <;> positivity

lemma thmA_fl_nonneg (S h D u a : ℝ) (n : ℤ) : 0 ≤ thmA_fl S h D u a n := by
  unfold thmA_fl; split_ifs <;> positivity

lemma thmA_norm_G (S : ℝ) (w : ℂ) :
    ‖thmA_G S w‖ = Real.exp ((w.im ^ 2 - w.re ^ 2) / S ^ 2) := by
  rw [thmA_G, Complex.norm_exp]
  congr 1
  have e : -(w ^ 2) / (S : ℂ) ^ 2 = ((1 / S ^ 2 : ℝ) : ℂ) * (-(w ^ 2)) := by push_cast; ring
  rw [e, Complex.re_ofReal_mul]
  have : (-(w ^ 2)).re = w.im ^ 2 - w.re ^ 2 := by simp [sq, Complex.mul_re]
  rw [this]; ring

lemma thmA_norm_G_le (S : ℝ) (w : ℂ) (hw : |w.im| < 1 / 2) :
    ‖thmA_G S w‖ ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(w.re ^ 2) / S ^ 2) := by
  rw [thmA_norm_G, ← Real.exp_add, Real.exp_le_exp]
  have h1 := abs_lt.mp hw
  have him : w.im ^ 2 ≤ 1 / 4 := by nlinarith
  calc (w.im ^ 2 - w.re ^ 2) / S ^ 2 = w.im ^ 2 / S ^ 2 + -(w.re ^ 2) / S ^ 2 := by ring
    _ ≤ (1 / 4) / S ^ 2 + -(w.re ^ 2) / S ^ 2 := by gcongr
    _ = 1 / (4 * S ^ 2) + -(w.re ^ 2) / S ^ 2 := by ring

lemma thmA_norm_Gn_le (S a : ℝ) (z : ℂ) (hz : |z.im| < 1 / 2) (n : ℤ) :
    ‖thmA_Gn S a z n‖ ≤ Real.exp (1 / (4 * S ^ 2))
      * Real.exp (-((z.re - thmA_cen a (S / 2) n) ^ 2) / S ^ 2) := by
  have := thmA_norm_G_le S (z - thmA_cen a (S / 2) n) (by simpa using hz)
  rw [show (z - ((thmA_cen a (S / 2) n : ℝ) : ℂ)).re = z.re - thmA_cen a (S / 2) n by simp]
    at this
  exact this

lemma thmA_G_neg (S : ℝ) (w : ℂ) : thmA_G S (-w) = thmA_G S w := by
  unfold thmA_G; rw [neg_sq]

lemma thmA_G_ofReal (S t : ℝ) :
    thmA_G S (t : ℂ) = ((Real.exp (-(t ^ 2) / S ^ 2) : ℝ) : ℂ) := by
  unfold thmA_G; rw [Complex.ofReal_exp]; push_cast; rfl

lemma thmA_Gn_ofReal (S a x : ℝ) (n : ℤ) :
    thmA_Gn S a (x : ℂ) n = ((Real.exp (-((x - thmA_cen a (S / 2) n) ^ 2) / S ^ 2) : ℝ) : ℂ) := by
  unfold thmA_Gn; rw [← Complex.ofReal_sub, thmA_G_ofReal]

lemma thmA_lattice_eq (S a : ℝ) (z : ℂ) :
    latticeTrace S a (S / 2) z = ∑' n : ℤ, thmA_Gn S a z n := by
  unfold latticeTrace thmA_Gn thmA_G thmA_cen; push_cast; rfl

/-- Lemma A.1 in the notation of this file. -/
lemma thmA_presence (S a : ℝ) (hS : 1 / 2 ≤ S) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖(∑' n : ℤ, thmA_Gn S a z n) - ((2 * Real.sqrt Real.pi : ℝ) : ℂ)‖
      ≤ 2 * Real.sqrt Real.pi * thmA_eps S := by
  have h := presence S a hS z hz
  have hconst : S * Real.sqrt Real.pi / (S / 2) = 2 * Real.sqrt Real.pi := by
    have : S ≠ 0 := by linarith
    field_simp
  rw [hconst, thmA_lattice_eq] at h
  unfold thmA_eps
  calc _ ≤ _ := h
    _ = _ := by ring

lemma thmA_eps_lt_one (S : ℝ) (hS : 1 / 2 ≤ S) : thmA_eps S < 1 := by
  have hSpos : 0 < S := by linarith
  have h1 : 2 * Real.pi / S ≤ 4 * Real.pi := by
    rw [div_le_iff₀ hSpos]; nlinarith [Real.pi_pos]
  have h2 : -4 * Real.pi ^ 2 + 2 * Real.pi / S < -2 := by nlinarith [Real.pi_gt_three]
  have h3 : Real.exp (-2) ≤ 1 / 3 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith [Real.add_one_le_exp 2]
  have := Real.exp_lt_exp.mpr h2
  unfold thmA_eps
  linarith

lemma thmA_eps_nonneg (S : ℝ) : 0 ≤ thmA_eps S := by unfold thmA_eps; positivity

lemma thmA_summable_lattice (S a : ℝ) (hS : 1 / 2 ≤ S) (z : ℂ) (hz : |z.im| < 1 / 2) :
    Summable (fun n : ℤ => thmA_Gn S a z n) := by
  by_contra hns
  have h := thmA_presence S a hS z hz
  have hp : 0 < 2 * Real.sqrt Real.pi := by
    have := Real.sqrt_pos.mpr Real.pi_pos; linarith
  rw [tsum_eq_zero_of_not_summable hns, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hp] at h
  have := thmA_eps_lt_one S hS
  nlinarith

lemma thmA_real_lattice (S a : ℝ) (hS : 1 / 2 ≤ S) (x : ℝ) :
    Summable (fun n : ℤ => Real.exp (-((x - thmA_cen a (S / 2) n) ^ 2) / S ^ 2)) ∧
    ∑' n : ℤ, Real.exp (-((x - thmA_cen a (S / 2) n) ^ 2) / S ^ 2)
      ≤ 2 * Real.sqrt Real.pi * (1 + thmA_eps S) := by
  have hz : |((x : ℂ)).im| < 1 / 2 := by norm_num
  have hs := thmA_summable_lattice S a hS x hz
  have hsr : Summable (fun n : ℤ => Real.exp (-((x - thmA_cen a (S / 2) n) ^ 2) / S ^ 2)) := by
    rw [← Complex.summable_ofReal]; exact hs.congr (fun n => thmA_Gn_ofReal S a x n)
  refine ⟨hsr, ?_⟩
  have h := thmA_presence S a hS x hz
  rw [tsum_congr (fun n => thmA_Gn_ofReal S a x n), ← Complex.ofReal_tsum,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h
  have := (abs_le.mp h).2
  nlinarith

/-! ### Geometric bounds on one-sided lattice sums -/

lemma thmA_geo_right (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n₀ : ℤ) :
    HasSum (fun n : ℤ => if n₀ ≤ n then r ^ (n - n₀).toNat else 0) (1 - r)⁻¹ := by
  have hg := hasSum_geometric_of_lt_one hr0 hr1
  have h1 : HasSum (fun n : ℕ => if 0 ≤ (n : ℤ) then r ^ (n : ℤ).toNat else 0) (1 - r)⁻¹ := by
    have e1 : (fun n : ℕ => if 0 ≤ (n : ℤ) then r ^ (n : ℤ).toNat else 0) = fun n => r ^ n := by
      funext n
      rw [if_pos (Int.natCast_nonneg n), Int.toNat_natCast]
    rw [e1]; exact hg
  have h2 : HasSum (fun n : ℕ => if 0 ≤ -((n : ℤ) + 1) then r ^ (-((n : ℤ) + 1)).toNat else 0)
      0 := by
    have e : (fun n : ℕ => if 0 ≤ -((n : ℤ) + 1) then r ^ (-((n : ℤ) + 1)).toNat else 0)
        = fun _ => (0 : ℝ) := by
      funext n
      have : ¬ (0 : ℤ) ≤ -((n : ℤ) + 1) := by omega
      rw [if_neg this]
    rw [e]; exact hasSum_zero
  have key := HasSum.of_nat_of_neg_add_one
    (f := fun m : ℤ => if 0 ≤ m then r ^ m.toNat else 0) h1 h2
  rw [add_zero] at key
  have e : (fun n : ℤ => if n₀ ≤ n then r ^ (n - n₀).toNat else 0) ∘ (Equiv.addRight n₀)
      = fun m : ℤ => if 0 ≤ m then r ^ m.toNat else 0 := by
    funext m
    simp only [Function.comp_apply, Equiv.coe_addRight, add_sub_cancel_right]
    by_cases hm : 0 ≤ m
    · have h' : n₀ ≤ m + n₀ := by omega
      rw [if_pos h', if_pos hm]
    · have h' : ¬ n₀ ≤ m + n₀ := by omega
      rw [if_neg h', if_neg hm]
  rw [← (Equiv.addRight n₀).hasSum_iff, e]
  exact key

lemma thmA_geo_left (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (n₁ : ℤ) :
    HasSum (fun n : ℤ => if n ≤ n₁ then r ^ (n₁ - n).toNat else 0) (1 - r)⁻¹ := by
  rw [← (Equiv.neg ℤ).hasSum_iff]
  convert thmA_geo_right r hr0 hr1 (-n₁) using 1
  funext m
  simp only [Function.comp_apply, Equiv.neg_apply]
  by_cases hm : -n₁ ≤ m
  · have h' : -m ≤ n₁ := by omega
    rw [if_pos h', if_pos hm, show n₁ - -m = m - -n₁ by ring]
  · have h' : ¬ -m ≤ n₁ := by omega
    rw [if_neg h', if_neg hm]

lemma thmA_term_right (S h D u a : ℝ) (hh : 0 < h) (hD : 0 ≤ D) (n : ℤ)
    (hn : u + D ≤ thmA_cen a h n) :
    ⌈(u + D - a) / h⌉ ≤ n ∧
    Real.exp (-((u - thmA_cen a h n) ^ 2) / S ^ 2)
      ≤ Real.exp (-(D ^ 2) / S ^ 2)
        * Real.exp (-(2 * D * h) / S ^ 2) ^ (n - ⌈(u + D - a) / h⌉).toNat := by
  unfold thmA_cen at hn ⊢
  have hle : ⌈(u + D - a) / h⌉ ≤ n := by
    rw [Int.ceil_le, div_le_iff₀ hh]; linarith
  refine ⟨hle, ?_⟩
  have hc : (u + D - a) / h ≤ (⌈(u + D - a) / h⌉ : ℝ) := Int.le_ceil _
  rw [div_le_iff₀ hh] at hc
  have hmZ : (((n - ⌈(u + D - a) / h⌉).toNat : ℕ) : ℤ) = n - ⌈(u + D - a) / h⌉ :=
    Int.toNat_of_nonneg (by omega)
  have hmR : (((n - ⌈(u + D - a) / h⌉).toNat : ℕ) : ℝ) = (n : ℝ) - (⌈(u + D - a) / h⌉ : ℝ) := by
    exact_mod_cast hmZ
  set m := (n - ⌈(u + D - a) / h⌉).toNat
  have ht : h * m ≤ a + n * h - u - D := by rw [hmR]; nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : -((u - (a + n * h)) ^ 2) ≤ -(D ^ 2) - 2 * D * h * m := by
    nlinarith [mul_nonneg hD (by linarith : (0:ℝ) ≤ a + n * h - u - D - h * m),
      sq_nonneg (a + n * h - u - D)]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  calc -((u - (a + n * h)) ^ 2) / S ^ 2 ≤ (-(D ^ 2) - 2 * D * h * m) / S ^ 2 :=
        div_le_div_of_nonneg_right key (sq_nonneg S)
    _ = -(D ^ 2) / S ^ 2 + m * (-(2 * D * h) / S ^ 2) := by ring

lemma thmA_term_left (S h D u a : ℝ) (hh : 0 < h) (hD : 0 ≤ D) (n : ℤ)
    (hn : thmA_cen a h n ≤ u - D) :
    n ≤ ⌊(u - D - a) / h⌋ ∧
    Real.exp (-((u - thmA_cen a h n) ^ 2) / S ^ 2)
      ≤ Real.exp (-(D ^ 2) / S ^ 2)
        * Real.exp (-(2 * D * h) / S ^ 2) ^ (⌊(u - D - a) / h⌋ - n).toNat := by
  unfold thmA_cen at hn ⊢
  have hle : n ≤ ⌊(u - D - a) / h⌋ := by
    rw [Int.le_floor, le_div_iff₀ hh]; linarith
  refine ⟨hle, ?_⟩
  have hc : (⌊(u - D - a) / h⌋ : ℝ) ≤ (u - D - a) / h := Int.floor_le _
  rw [le_div_iff₀ hh] at hc
  have hmZ : (((⌊(u - D - a) / h⌋ - n).toNat : ℕ) : ℤ) = ⌊(u - D - a) / h⌋ - n :=
    Int.toNat_of_nonneg (by omega)
  have hmR : (((⌊(u - D - a) / h⌋ - n).toNat : ℕ) : ℝ) = (⌊(u - D - a) / h⌋ : ℝ) - (n : ℝ) := by
    exact_mod_cast hmZ
  set m := (⌊(u - D - a) / h⌋ - n).toNat
  have ht : h * m ≤ u - D - (a + n * h) := by rw [hmR]; nlinarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have key : -((u - (a + n * h)) ^ 2) ≤ -(D ^ 2) - 2 * D * h * m := by
    nlinarith [mul_nonneg hD (by linarith : (0:ℝ) ≤ u - D - (a + n * h) - h * m),
      sq_nonneg (u - D - (a + n * h))]
  rw [← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  calc -((u - (a + n * h)) ^ 2) / S ^ 2 ≤ (-(D ^ 2) - 2 * D * h * m) / S ^ 2 :=
        div_le_div_of_nonneg_right key (sq_nonneg S)
    _ = -(D ^ 2) / S ^ 2 + m * (-(2 * D * h) / S ^ 2) := by ring

lemma thmA_ratio_lt_one (S h D : ℝ) (hS : 0 < S) (hh : 0 < h) (hD : 0 < D) :
    Real.exp (-(2 * D * h) / S ^ 2) < 1 := by
  rw [Real.exp_lt_one_iff]
  have : 0 < 2 * D * h / S ^ 2 := by positivity
  rw [neg_div]; linarith

lemma thmA_sum_right (S h D u a : ℝ) (hS : 0 < S) (hh : 0 < h) (hD : 0 < D) :
    Summable (thmA_fr S h D u a) ∧
    ∑' n : ℤ, thmA_fr S h D u a n
      ≤ Real.exp (-(D ^ 2) / S ^ 2) / (1 - Real.exp (-(2 * D * h) / S ^ 2)) := by
  have hr0 : 0 ≤ Real.exp (-(2 * D * h) / S ^ 2) := (Real.exp_pos _).le
  have hr1 := thmA_ratio_lt_one S h D hS hh hD
  have hb := (thmA_geo_right _ hr0 hr1 ⌈(u + D - a) / h⌉).mul_left (Real.exp (-(D ^ 2) / S ^ 2))
  have hle : ∀ n : ℤ, thmA_fr S h D u a n
      ≤ Real.exp (-(D ^ 2) / S ^ 2) * (if ⌈(u + D - a) / h⌉ ≤ n then
          Real.exp (-(2 * D * h) / S ^ 2) ^ (n - ⌈(u + D - a) / h⌉).toNat else 0) := by
    intro n
    unfold thmA_fr
    split_ifs with h1 h2 h2
    · exact (thmA_term_right S h D u a hh hD.le n h1).2
    · exact absurd (thmA_term_right S h D u a hh hD.le n h1).1 h2
    · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hr0 _)
    · simp
  have hs := Summable.of_nonneg_of_le (thmA_fr_nonneg S h D u a) hle hb.summable
  refine ⟨hs, ?_⟩
  calc _ ≤ _ := hs.tsum_le_tsum hle hb.summable
    _ = _ := hb.tsum_eq
    _ = _ := (div_eq_mul_inv _ _).symm

lemma thmA_sum_left (S h D u a : ℝ) (hS : 0 < S) (hh : 0 < h) (hD : 0 < D) :
    Summable (thmA_fl S h D u a) ∧
    ∑' n : ℤ, thmA_fl S h D u a n
      ≤ Real.exp (-(D ^ 2) / S ^ 2) / (1 - Real.exp (-(2 * D * h) / S ^ 2)) := by
  have hr0 : 0 ≤ Real.exp (-(2 * D * h) / S ^ 2) := (Real.exp_pos _).le
  have hr1 := thmA_ratio_lt_one S h D hS hh hD
  have hb := (thmA_geo_left _ hr0 hr1 ⌊(u - D - a) / h⌋).mul_left (Real.exp (-(D ^ 2) / S ^ 2))
  have hle : ∀ n : ℤ, thmA_fl S h D u a n
      ≤ Real.exp (-(D ^ 2) / S ^ 2) * (if n ≤ ⌊(u - D - a) / h⌋ then
          Real.exp (-(2 * D * h) / S ^ 2) ^ (⌊(u - D - a) / h⌋ - n).toNat else 0) := by
    intro n
    unfold thmA_fl
    split_ifs with h1 h2 h2
    · exact (thmA_term_left S h D u a hh hD.le n h1).2
    · exact absurd (thmA_term_left S h D u a hh hD.le n h1).1 h2
    · exact mul_nonneg (Real.exp_pos _).le (pow_nonneg hr0 _)
    · simp
  have hs := Summable.of_nonneg_of_le (thmA_fl_nonneg S h D u a) hle hb.summable
  refine ⟨hs, ?_⟩
  calc _ ≤ _ := hs.tsum_le_tsum hle hb.summable
    _ = _ := hb.tsum_eq
    _ = _ := (div_eq_mul_inv _ _).symm

lemma thmA_q_eq (S L : ℝ) (hS : 0 < S) :
    Real.exp (-(2 * L * (S / 2)) / S ^ 2) = Real.exp (-L / S) := by
  congr 1; field_simp

lemma thmA_exp_merge (S L : ℝ) :
    Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(L ^ 2) / S ^ 2) = Real.exp ((1 / 4 - L ^ 2) / S ^ 2) := by
  rw [← Real.exp_add]; congr 1; ring

lemma thmA_one_sub_q_pos (S L : ℝ) (hS : 0 < S) (hL : 0 < L) : 0 < 1 - Real.exp (-L / S) := by
  have : Real.exp (-L / S) < 1 := by
    rw [Real.exp_lt_one_iff, neg_div]; have := div_pos hL hS; linarith
  linarith

/-! ### Points 1–3 of Theorem A -/

/-- **Theorem A, point 1 (interior zeros).** For `S ≥ 1/2`, `L > 0`, `C` the lattice points
`a + (S/2) n` of `[A, B]`, and `z` in the strip with `Re z ∈ [A + L, B − L]`:
`‖ω(z) − 1‖ ≤ ε_S + τ_S(L)`, whatever `Im z`. -/
theorem thmA_interior (S a A B L : ℝ) (hS : 1 / 2 ≤ S) (hL : 0 < L) (C : Finset ℤ)
    (hC : ∀ n, n ∈ C ↔ A ≤ thmA_cen a (S / 2) n ∧ thmA_cen a (S / 2) n ≤ B)
    (z : ℂ) (hz : |z.im| < 1 / 2) (hx : A + L ≤ z.re ∧ z.re ≤ B - L) :
    ‖thmA_omega S a C z - 1‖ ≤ thmA_eps S + thmA_tau S L := by
  have hSpos : 0 < S := by linarith
  have hh : 0 < S / 2 := by linarith
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hsum := thmA_summable_lattice S a hS z hz
  have hsplit : ∀ n, thmA_Gn S a z n = (if n ∈ C then thmA_Gn S a z n else 0)
      + (if n ∈ C then 0 else thmA_Gn S a z n) := by
    intro n; split_ifs <;> simp
  have hs1 : Summable (fun n => if n ∈ C then thmA_Gn S a z n else 0) :=
    summable_of_ne_finset_zero (s := C) (fun n hn => if_neg hn)
  have hs2 : Summable (fun n => if n ∈ C then 0 else thmA_Gn S a z n) := by
    refine (hsum.sub hs1).congr (fun n => ?_); split_ifs <;> simp
  have htsum : ∑' n, thmA_Gn S a z n = ∑ n ∈ C, thmA_Gn S a z n
      + ∑' n, (if n ∈ C then 0 else thmA_Gn S a z n) := by
    rw [tsum_congr hsplit, hs1.tsum_add hs2, tsum_eq_sum (s := C) (fun n hn => if_neg hn)]
    congr 1
    exact Finset.sum_congr rfl (fun n hn => if_pos hn)
  have hpres := thmA_presence S a hS z hz
  obtain ⟨hsr, hbr⟩ := thmA_sum_right S (S / 2) L z.re a hSpos hh hL
  obtain ⟨hsl, hbl⟩ := thmA_sum_left S (S / 2) L z.re a hSpos hh hL
  have hRestle : ∀ n, ‖(if n ∈ C then 0 else thmA_Gn S a z n)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * (thmA_fr S (S / 2) L z.re a n + thmA_fl S (S / 2) L z.re a n) := by
    intro n
    have hnn1 := thmA_fr_nonneg S (S / 2) L z.re a n
    have hnn2 := thmA_fl_nonneg S (S / 2) L z.re a n
    by_cases hn : n ∈ C
    · rw [if_pos hn, norm_zero]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hnn1 hnn2)
    · rw [if_neg hn]
      have hG := thmA_norm_Gn_le S a z hz n
      have hnC := (not_congr (hC n)).mp hn
      rw [not_and_or, not_le, not_le] at hnC
      refine hG.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
      rcases hnC with h | h
      · have : thmA_cen a (S / 2) n ≤ z.re - L := by linarith
        unfold thmA_fl; rw [if_pos this]; linarith
      · have : z.re + L ≤ thmA_cen a (S / 2) n := by linarith
        unfold thmA_fr; rw [if_pos this]; linarith
  have hRest := tsum_of_norm_bounded ((hsr.hasSum.add hsl.hasSum).mul_left
    (Real.exp (1 / (4 * S ^ 2)))) hRestle
  have hc₀ : 0 < 1 / (2 * Real.sqrt Real.pi) := by positivity
  have hone : ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) * ((2 * Real.sqrt Real.pi : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, one_div, inv_mul_cancel₀ (by positivity), Complex.ofReal_one]
  have hω : thmA_omega S a C z - 1 = ((1 / (2 * Real.sqrt Real.pi) : ℝ) : ℂ) *
      ((∑' n, thmA_Gn S a z n - ((2 * Real.sqrt Real.pi : ℝ) : ℂ))
        - ∑' n, (if n ∈ C then 0 else thmA_Gn S a z n)) := by
    rw [htsum]; unfold thmA_omega
    linear_combination hone
  have h1q := thmA_one_sub_q_pos S L hSpos hL
  rw [thmA_q_eq S L hSpos] at hbr hbl
  calc ‖thmA_omega S a C z - 1‖
      = 1 / (2 * Real.sqrt Real.pi) * ‖(∑' n, thmA_Gn S a z n - ((2 * Real.sqrt Real.pi : ℝ) : ℂ))
        - ∑' n, (if n ∈ C then 0 else thmA_Gn S a z n)‖ := by
        rw [hω, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
    _ ≤ 1 / (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi * thmA_eps S
        + Real.exp (1 / (4 * S ^ 2)) * (∑' n, thmA_fr S (S / 2) L z.re a n
          + ∑' n, thmA_fl S (S / 2) L z.re a n)) := by
        gcongr
        exact (norm_sub_le _ _).trans (add_le_add hpres hRest)
    _ ≤ 1 / (2 * Real.sqrt Real.pi) * (2 * Real.sqrt Real.pi * thmA_eps S
        + Real.exp (1 / (4 * S ^ 2)) * (Real.exp (-(L ^ 2) / S ^ 2) / (1 - Real.exp (-L / S))
          + Real.exp (-(L ^ 2) / S ^ 2) / (1 - Real.exp (-L / S)))) := by
        gcongr
    _ = thmA_eps S + thmA_tau S L := by
        unfold thmA_tau
        rw [← thmA_exp_merge]
        field_simp
        ring

/-- **Theorem A, point 3 (border zeros).** For `S ≥ 1/2` and any `z` in the strip,
`‖ω(z)‖ ≤ e^{1/(4S²)} (1 + ε_S)`. -/
theorem thmA_border (S a : ℝ) (hS : 1 / 2 ≤ S) (C : Finset ℤ) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖thmA_omega S a C z‖ ≤ Real.exp (1 / (4 * S ^ 2)) * (1 + thmA_eps S) := by
  obtain ⟨hs, hb⟩ := thmA_real_lattice S a hS z.re
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc₀ : 0 < 1 / (2 * Real.sqrt Real.pi) := by positivity
  calc ‖thmA_omega S a C z‖ = 1 / (2 * Real.sqrt Real.pi) * ‖∑ n ∈ C, thmA_Gn S a z n‖ := by
        unfold thmA_omega; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
    _ ≤ 1 / (2 * Real.sqrt Real.pi) * ∑ n ∈ C, ‖thmA_Gn S a z n‖ := by
        gcongr; exact norm_sum_le _ _
    _ ≤ 1 / (2 * Real.sqrt Real.pi) * ∑ n ∈ C, (Real.exp (1 / (4 * S ^ 2))
          * Real.exp (-((z.re - thmA_cen a (S / 2) n) ^ 2) / S ^ 2)) := by
        gcongr with n hn; exact thmA_norm_Gn_le S a z hz n
    _ = 1 / (2 * Real.sqrt Real.pi) * (Real.exp (1 / (4 * S ^ 2))
          * ∑ n ∈ C, Real.exp (-((z.re - thmA_cen a (S / 2) n) ^ 2) / S ^ 2)) := by
        rw [← Finset.mul_sum]
    _ ≤ 1 / (2 * Real.sqrt Real.pi) * (Real.exp (1 / (4 * S ^ 2))
          * ∑' n, Real.exp (-((z.re - thmA_cen a (S / 2) n) ^ 2) / S ^ 2)) := by
        gcongr; exact hs.sum_le_tsum C (fun n _ => (Real.exp_pos _).le)
    _ ≤ 1 / (2 * Real.sqrt Real.pi) * (Real.exp (1 / (4 * S ^ 2))
          * (2 * Real.sqrt Real.pi * (1 + thmA_eps S))) := by gcongr
    _ = _ := by field_simp

lemma thmA_exp_le_e (S : ℝ) (hS : 1 / 2 ≤ S) : Real.exp (1 / (4 * S ^ 2)) ≤ Real.exp 1 := by
  apply Real.exp_le_exp.mpr
  rw [div_le_one (by positivity)]
  nlinarith

/-- Point 3, with the paper's constant `e(1 + ε_S)`. -/
theorem thmA_border_e (S a : ℝ) (hS : 1 / 2 ≤ S) (C : Finset ℤ) (z : ℂ) (hz : |z.im| < 1 / 2) :
    ‖thmA_omega S a C z‖ ≤ Real.exp 1 * (1 + thmA_eps S) :=
  (thmA_border S a hS C z hz).trans
    (mul_le_mul_of_nonneg_right (thmA_exp_le_e S hS) (by linarith [thmA_eps_nonneg S]))

/-! ### The global count -/

/-- **Symmetry of the spectrum with multiplicities**: `γ ↦ −γ` (i.e. `ρ ↦ 1 − ρ`) is realised by a
bijection of the index set. Source: the functional equation `ξ(s) = ξ(1 − s)` (Riemann 1859), which preserves
orders of vanishing. `Spectrum.neg` only gives the set-level statement, not the multiplicities. Stated here as
a structure, and **proved** for every `Spectrum` in the companion file `A07_03_ZeroCount.lean`
(`PresenceCount.spectrum_symmetric`). -/
structure thmA_SpectrumSymmetric (Z : Spectrum ι) : Prop where
  symm : ∃ e : ι ≃ ι, ∀ i, Z.γ (e i) = -Z.γ i

/-- The cross term `e^{−(z² + c²)/S²}`. -/
def thmA_X (S c : ℝ) (z : ℂ) : ℂ := Complex.exp (-(z ^ 2 + (c : ℂ) ^ 2) / (S : ℂ) ^ 2)

/-- The trace `𝒯_C = (1/4√π) Σ_{c ∈ C} Q_S(F_{S,c})`. -/
def thmA_trace (Z : Spectrum ι) (S a : ℝ) (C : Finset ℤ) : ℝ :=
  1 / (4 * Real.sqrt Real.pi) * ∑ n ∈ C, Q Z.γ (F S (thmA_cen a (S / 2) n))

/-- `ω(ρ)` for the zeros of positive height, `0` for the others. -/
def thmA_omegaPos (Z : Spectrum ι) (S a : ℝ) (C : Finset ℤ) (i : ι) : ℂ :=
  if 0 < (Z.γ i).re then thmA_omega S a C (Z.γ i) else 0

/-- The rest `R`: zeros of height `≤ 0` and the cross terms. -/
def thmA_R (Z : Spectrum ι) (S a : ℝ) (C : Finset ℤ) : ℝ :=
  1 / (2 * Real.sqrt Real.pi) * ∑ n ∈ C,
    ((∑' i, if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - thmA_cen a (S / 2) n)).re)
      + ∑' i, (thmA_X S (thmA_cen a (S / 2) n) (Z.γ i)).re)

/-- Interior zeros: height in `[A + L, B − L]`. -/
def thmA_Int (Z : Spectrum ι) (A B L : ℝ) (i : ι) : Prop :=
  A + L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B - L

/-- Border zeros: positive height in `[A − L, B + L]`, not interior. -/
def thmA_Bord (Z : Spectrum ι) (A B L : ℝ) (i : ι) : Prop :=
  0 < (Z.γ i).re ∧ (A - L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B + L) ∧ ¬ thmA_Int Z A B L i

/-- Exterior zeros: positive height outside `[A − L, B + L]`. -/
def thmA_Ext (Z : Spectrum ι) (A B L : ℝ) (i : ι) : Prop :=
  0 < (Z.γ i).re ∧ ¬ (A - L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B + L)

lemma thmA_X_eq (S c : ℝ) (z : ℂ) :
    thmA_X S c z = ((Real.exp (-(c ^ 2) / S ^ 2) : ℝ) : ℂ) * thmA_G S z := by
  unfold thmA_X thmA_G; rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring

lemma thmA_F_sq (S c : ℝ) (z : ℂ) :
    F S c z ^ 2 = thmA_G S (z - c) + thmA_G S (z + c) + 2 * thmA_X S c z := by
  have e1 : ∀ w : ℂ, Complex.exp (-(w ^ 2) / (2 * (S : ℂ) ^ 2)) ^ 2 = thmA_G S w := by
    intro w; unfold thmA_G; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Complex.exp (-((z - c) ^ 2) / (2 * (S : ℂ) ^ 2))
      * Complex.exp (-((z + c) ^ 2) / (2 * (S : ℂ) ^ 2)) = thmA_X S c z := by
    unfold thmA_X; rw [← Complex.exp_add]; congr 1; ring
  unfold F g
  linear_combination e1 (z - c) + e1 (z + c) + 2 * e2

lemma thmA_sg (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : ℝ) :
    Summable (fun i => Real.exp (-(((Z.γ i).re - c) ^ 2) / S ^ 2)) :=
  (summable_gauss Z (1 / S ^ 2) c (by positivity)).congr (fun i => by congr 1; ring)

lemma thmA_norm_Gz_le (Z : Spectrum ι) (S c : ℝ) (i : ι) :
    ‖thmA_G S (Z.γ i - c)‖
      ≤ Real.exp (1 / (4 * S ^ 2)) * Real.exp (-(((Z.γ i).re - c) ^ 2) / S ^ 2) := by
  have := thmA_norm_G_le S (Z.γ i - c) (by simpa using Z.strip i)
  rw [show (Z.γ i - (c : ℂ)).re = (Z.γ i).re - c by simp] at this
  exact this

lemma thmA_summable_G (Z : Spectrum ι) (S : ℝ) (hS : 0 < S) (c : ℝ) :
    Summable (fun i => thmA_G S (Z.γ i - c)) :=
  Summable.of_norm_bounded ((thmA_sg Z S hS c).mul_left _) (thmA_norm_Gz_le Z S c)

lemma thmA_re_summable {f : ι → ℂ} (h : Summable f) : Summable (fun i => (f i).re) := by
  simpa using Complex.reCLM.summable h

lemma thmA_summable_ite {β : Type*} [NormedAddCommGroup β] [CompleteSpace β] {f : ι → β}
    (hf : Summable f) (p : ι → Prop) [DecidablePred p] :
    Summable (fun i => if p i then f i else 0) := by
  have := hf.indicator {i | p i}
  convert this using 1; funext i; simp [Set.indicator_apply]

lemma thmA_summable_ite' {β : Type*} [NormedAddCommGroup β] [CompleteSpace β] {f : ι → β}
    (hf : Summable f) (p : ι → Prop) [DecidablePred p] :
    Summable (fun i => if p i then 0 else f i) := by
  have := hf.indicator {i | ¬ p i}
  convert this using 1; funext i; by_cases h : p i <;> simp [h]

lemma thmA_summable_omega (Z : Spectrum ι) (S a : ℝ) (hS : 0 < S) (C : Finset ℤ) :
    Summable (fun i => thmA_omega S a C (Z.γ i)) := by
  unfold thmA_omega thmA_Gn
  exact (summable_sum (fun n _ => thmA_summable_G Z S hS _)).mul_left _

lemma thmA_summable_norm_omega (Z : Spectrum ι) (S a : ℝ) (hS : 0 < S) (C : Finset ℤ) :
    Summable (fun i => ‖thmA_omega S a C (Z.γ i)‖) := by
  have hb : Summable (fun i => 1 / (2 * Real.sqrt Real.pi) * ∑ n ∈ C, (Real.exp (1 / (4 * S ^ 2))
      * Real.exp (-(((Z.γ i).re - thmA_cen a (S / 2) n) ^ 2) / S ^ 2))) :=
    (summable_sum (fun n _ => (thmA_sg Z S hS _).mul_left _)).mul_left _
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hb
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hc₀ : 0 < 1 / (2 * Real.sqrt Real.pi) := by positivity
  unfold thmA_omega
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc₀]
  gcongr
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun n _ => ?_))
  exact thmA_norm_Gz_le Z S _ i

/-- `Q_S(F_{S,c}) = 2 Σ_ρ G_S(γ − c) + 2 Σ_ρ e^{−(γ² + c²)/S²}` (symmetry `γ ↦ −γ`). -/
lemma thmA_Q_wheel (Z : Spectrum ι) (hsym : thmA_SpectrumSymmetric Z) (S : ℝ) (hS : 0 < S)
    (c : ℝ) :
    Q Z.γ (F S c) = 2 * ∑' i, (thmA_G S (Z.γ i - c)).re + 2 * ∑' i, (thmA_X S c (Z.γ i)).re := by
  obtain ⟨e, he⟩ := hsym.symm
  have h1 := thmA_re_summable (thmA_summable_G Z S hS c)
  have hX : Summable (fun i => (thmA_X S c (Z.γ i)).re) := by
    apply thmA_re_summable
    have := (thmA_summable_G Z S hS 0).mul_left ((Real.exp (-(c ^ 2) / S ^ 2) : ℝ) : ℂ)
    refine this.congr (fun i => ?_)
    rw [thmA_X_eq]; simp
  have hplus : ∀ i, (thmA_G S (Z.γ i + c)).re = (thmA_G S (Z.γ (e i) - c)).re := by
    intro i; rw [he, show -Z.γ i - (c : ℂ) = -(Z.γ i + c) by ring, thmA_G_neg]
  have h2 : Summable (fun i => (thmA_G S (Z.γ i + c)).re) := by
    have := (e.summable_iff (f := fun j => (thmA_G S (Z.γ j - c)).re)).mpr h1
    exact this.congr (fun i => (hplus i).symm)
  have hsum2 : ∑' i, (thmA_G S (Z.γ i + c)).re = ∑' i, (thmA_G S (Z.γ i - c)).re := by
    rw [tsum_congr hplus]; exact e.tsum_eq (fun j => (thmA_G S (Z.γ j - c)).re)
  unfold Q
  have hpt : ∀ i, (F S c (Z.γ i) ^ 2).re = (thmA_G S (Z.γ i - c)).re
      + (thmA_G S (Z.γ i + c)).re + 2 * (thmA_X S c (Z.γ i)).re := by
    intro i; rw [thmA_F_sq]; simp [Complex.add_re, Complex.mul_re]
  have H := (h1.hasSum.add h2.hasSum).add (hX.hasSum.mul_left 2)
  rw [tsum_congr hpt, H.tsum_eq, hsum2]
  ring

/-- **Theorem A, decomposition.** `𝒯_C = Re Σ_{ρ, t_ρ > 0} ω(ρ) + R` (the series converges). -/
theorem thmA_decomp (Z : Spectrum ι) (hsym : thmA_SpectrumSymmetric Z) (S a : ℝ) (hS : 0 < S)
    (C : Finset ℤ) :
    Summable (thmA_omegaPos Z S a C) ∧
    thmA_trace Z S a C = (∑' i, thmA_omegaPos Z S a C i).re + thmA_R Z S a C := by
  have hG : ∀ n : ℤ, Summable (fun i => thmA_G S (Z.γ i - thmA_cen a (S / 2) n)) :=
    fun n => thmA_summable_G Z S hS _
  have hωp : Summable (thmA_omegaPos Z S a C) :=
    thmA_summable_ite (thmA_summable_omega Z S a hS C) (fun i => 0 < (Z.γ i).re)
  refine ⟨hωp, ?_⟩
  have hre : (∑' i, thmA_omegaPos Z S a C i).re = 1 / (2 * Real.sqrt Real.pi) * ∑ n ∈ C,
      ∑' i, (if 0 < (Z.γ i).re then (thmA_G S (Z.γ i - thmA_cen a (S / 2) n)).re else 0) := by
    rw [Complex.re_tsum hωp]
    have hpt : ∀ i, (thmA_omegaPos Z S a C i).re = 1 / (2 * Real.sqrt Real.pi) * ∑ n ∈ C,
        (if 0 < (Z.γ i).re then (thmA_G S (Z.γ i - thmA_cen a (S / 2) n)).re else 0) := by
      intro i; unfold thmA_omegaPos thmA_omega thmA_Gn
      split_ifs with h
      · rw [Complex.re_ofReal_mul, Complex.re_sum]
      · simp
    rw [tsum_congr hpt, tsum_mul_left, Summable.tsum_finsetSum
      (fun n _ => thmA_summable_ite (thmA_re_summable (hG n)) _)]
  have hsplit : ∀ n : ℤ, ∑' i, (thmA_G S (Z.γ i - thmA_cen a (S / 2) n)).re
      = ∑' i, (if 0 < (Z.γ i).re then (thmA_G S (Z.γ i - thmA_cen a (S / 2) n)).re else 0)
        + ∑' i, (if 0 < (Z.γ i).re then 0 else (thmA_G S (Z.γ i - thmA_cen a (S / 2) n)).re) := by
    intro n
    have h1 := thmA_summable_ite (thmA_re_summable (hG n)) (fun i => 0 < (Z.γ i).re)
    have h2 := thmA_summable_ite' (thmA_re_summable (hG n)) (fun i => 0 < (Z.γ i).re)
    rw [← (h1.hasSum.add h2.hasSum).tsum_eq]
    exact tsum_congr (fun i => by split_ifs <;> simp)
  unfold thmA_trace thmA_R
  rw [hre]
  simp_rw [thmA_Q_wheel Z hsym S hS, hsplit]
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun n _ => ?_)
  have hsq : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  field_simp
  ring

open Classical in
/-- **Theorem A (Presence, global count).** Under the symmetry of the spectrum, for `S ≥ 1/2`,
`0 ≤ A`, `L > 0` and `C` the lattice points `a + (S/2)n` of `[A, B]`:
`|𝒯_C − N_int| ≤ (ε_S + τ_S(L)) N_int + e(1 + ε_S) N_bord + Σ_ext |ω| + |R|`,
where the exterior series converges. With points 2 and 4 this is the paper's Theorem A. -/
theorem thmA_count (Z : Spectrum ι) (hsym : thmA_SpectrumSymmetric Z) (S a A B L : ℝ)
    (hS : 1 / 2 ≤ S) (hA : 0 ≤ A) (hL : 0 < L) (C : Finset ℤ)
    (hC : ∀ n, n ∈ C ↔ A ≤ thmA_cen a (S / 2) n ∧ thmA_cen a (S / 2) n ≤ B) :
    {i | thmA_Int Z A B L i}.Finite ∧ {i | thmA_Bord Z A B L i}.Finite ∧
    Summable (fun i => if thmA_Ext Z A B L i then ‖thmA_omega S a C (Z.γ i)‖ else 0) ∧
    |thmA_trace Z S a C - {i | thmA_Int Z A B L i}.ncard|
      ≤ (thmA_eps S + thmA_tau S L) * {i | thmA_Int Z A B L i}.ncard
        + Real.exp 1 * (1 + thmA_eps S) * {i | thmA_Bord Z A B L i}.ncard
        + ∑' i, (if thmA_Ext Z A B L i then ‖thmA_omega S a C (Z.γ i)‖ else 0)
        + |thmA_R Z S a C| := by
  classical
  have hSpos : 0 < S := by linarith
  have hfI : {i | thmA_Int Z A B L i}.Finite :=
    (finite_re_le Z (|A| + |B| + L)).subset (fun i hi => by
      obtain ⟨h1, h2⟩ := hi
      show |(Z.γ i).re| ≤ |A| + |B| + L
      rw [abs_le]; constructor <;>
        linarith [neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B])
  have hfB : {i | thmA_Bord Z A B L i}.Finite :=
    (finite_re_le Z (|A| + |B| + L)).subset (fun i hi => by
      obtain ⟨_, ⟨h1, h2⟩, _⟩ := hi
      show |(Z.γ i).re| ≤ |A| + |B| + L
      rw [abs_le]; constructor <;>
        linarith [neg_abs_le A, le_abs_self B, abs_nonneg A, abs_nonneg B])
  have hω := thmA_summable_omega Z S a hSpos C
  have hωn := thmA_summable_norm_omega Z S a hSpos C
  have hsE := thmA_summable_ite hωn (fun i => thmA_Ext Z A B L i)
  refine ⟨hfI, hfB, hsE, ?_⟩
  obtain ⟨-, hdec⟩ := thmA_decomp Z hsym S a hSpos C
  -- pointwise decomposition of ωPos
  have hpt : ∀ i, thmA_omegaPos Z S a C i
      = (if thmA_Int Z A B L i then thmA_omega S a C (Z.γ i) else 0)
      + (if thmA_Bord Z A B L i then thmA_omega S a C (Z.γ i) else 0)
      + (if thmA_Ext Z A B L i then thmA_omega S a C (Z.γ i) else 0) := by
    intro i
    unfold thmA_omegaPos thmA_Bord thmA_Ext
    by_cases hi : thmA_Int Z A B L i
    · have hp : 0 < (Z.γ i).re := by obtain ⟨h1, _⟩ := hi; linarith
      have hw : A - L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B + L := by
        obtain ⟨h1, h2⟩ := hi; constructor <;> linarith
      rw [if_pos hp, if_pos hi, if_neg (fun h => h.2.2 hi), if_neg (fun h => h.2 hw)]
      simp
    · by_cases hp : 0 < (Z.γ i).re
      · by_cases hw : A - L ≤ (Z.γ i).re ∧ (Z.γ i).re ≤ B + L
        · rw [if_pos hp, if_neg hi, if_pos ⟨hp, hw, hi⟩, if_neg (fun h => h.2 hw)]
          simp
        · rw [if_pos hp, if_neg hi, if_neg (fun h => hw h.2.1), if_pos ⟨hp, hw⟩]
          simp
      · rw [if_neg hp, if_neg hi, if_neg (fun h => hp h.1), if_neg (fun h => hp h.1)]
        simp
  have hs1 := thmA_summable_ite hω (fun i => thmA_Int Z A B L i)
  have hs2 := thmA_summable_ite hω (fun i => thmA_Bord Z A B L i)
  have hs3 := thmA_summable_ite hω (fun i => thmA_Ext Z A B L i)
  have hSig : ∑' i, thmA_omegaPos Z S a C i
      = ∑' i, (if thmA_Int Z A B L i then thmA_omega S a C (Z.γ i) else 0)
      + ∑' i, (if thmA_Bord Z A B L i then thmA_omega S a C (Z.γ i) else 0)
      + ∑' i, (if thmA_Ext Z A B L i then thmA_omega S a C (Z.γ i) else 0) := by
    rw [tsum_congr hpt]
    exact ((hs1.hasSum.add hs2.hasSum).add hs3.hasSum).tsum_eq
  have hI : ∑' i, (if thmA_Int Z A B L i then thmA_omega S a C (Z.γ i) else 0)
      = ∑ i ∈ hfI.toFinset, thmA_omega S a C (Z.γ i) := by
    rw [tsum_eq_sum (s := hfI.toFinset) (fun i hi => if_neg (by
      intro h; exact hi ((Set.Finite.mem_toFinset hfI).mpr h)))]
    exact Finset.sum_congr rfl (fun i hi => if_pos ((Set.Finite.mem_toFinset hfI).mp hi))
  have hB : ∑' i, (if thmA_Bord Z A B L i then thmA_omega S a C (Z.γ i) else 0)
      = ∑ i ∈ hfB.toFinset, thmA_omega S a C (Z.γ i) := by
    rw [tsum_eq_sum (s := hfB.toFinset) (fun i hi => if_neg (by
      intro h; exact hi ((Set.Finite.mem_toFinset hfB).mpr h)))]
    exact Finset.sum_congr rfl (fun i hi => if_pos ((Set.Finite.mem_toFinset hfB).mp hi))
  have hcI : ({i | thmA_Int Z A B L i}.ncard : ℝ) = hfI.toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ hfI]
  have hcB : ({i | thmA_Bord Z A B L i}.ncard : ℝ) = hfB.toFinset.card := by
    rw [Set.ncard_eq_toFinset_card _ hfB]
  -- the three bounds
  have hbI : |(∑ i ∈ hfI.toFinset, thmA_omega S a C (Z.γ i)).re - hfI.toFinset.card|
      ≤ (thmA_eps S + thmA_tau S L) * hfI.toFinset.card := by
    rw [Complex.re_sum]
    have e : ∑ i ∈ hfI.toFinset, (thmA_omega S a C (Z.γ i)).re - (hfI.toFinset.card : ℝ)
        = ∑ i ∈ hfI.toFinset, ((thmA_omega S a C (Z.γ i)).re - 1) := by
      rw [Finset.sum_sub_distrib]; simp
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ hfI.toFinset, |(thmA_omega S a C (Z.γ i)).re - 1|
        ≤ ∑ i ∈ hfI.toFinset, (thmA_eps S + thmA_tau S L) := by
          refine Finset.sum_le_sum (fun i hi => ?_)
          have hP := (Set.Finite.mem_toFinset hfI).mp hi
          have := thmA_interior S a A B L hS hL C hC (Z.γ i) (Z.strip i) hP
          calc |(thmA_omega S a C (Z.γ i)).re - 1| = |(thmA_omega S a C (Z.γ i) - 1).re| := by
                simp
            _ ≤ ‖thmA_omega S a C (Z.γ i) - 1‖ := Complex.abs_re_le_norm _
            _ ≤ _ := this
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbB : |(∑ i ∈ hfB.toFinset, thmA_omega S a C (Z.γ i)).re|
      ≤ Real.exp 1 * (1 + thmA_eps S) * hfB.toFinset.card := by
    refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans ?_)
    calc ∑ i ∈ hfB.toFinset, ‖thmA_omega S a C (Z.γ i)‖
        ≤ ∑ i ∈ hfB.toFinset, Real.exp 1 * (1 + thmA_eps S) :=
          Finset.sum_le_sum (fun i _ => thmA_border_e S a hS C (Z.γ i) (Z.strip i))
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  have hbE : |(∑' i, (if thmA_Ext Z A B L i then thmA_omega S a C (Z.γ i) else 0)).re|
      ≤ ∑' i, (if thmA_Ext Z A B L i then ‖thmA_omega S a C (Z.γ i)‖ else 0) := by
    have hn : ∀ i, ‖(if thmA_Ext Z A B L i then thmA_omega S a C (Z.γ i) else 0)‖
        = (if thmA_Ext Z A B L i then ‖thmA_omega S a C (Z.γ i)‖ else 0) := by
      intro i; split_ifs <;> simp
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_tsum_le_tsum_norm ?_).trans (le_of_eq (tsum_congr hn))
    exact hsE.congr (fun i => (hn i).symm)
  rw [hdec, hSig, hI, hB, Complex.add_re, Complex.add_re, hcI, hcB]
  have k1 := abs_le.mp hbI
  have k2 := abs_le.mp hbB
  have k3 := abs_le.mp hbE
  rw [abs_le]
  constructor <;> linarith [neg_abs_le (thmA_R Z S a C), le_abs_self (thmA_R Z S a C)]

end ThmA

end Final4

end Topimatic
