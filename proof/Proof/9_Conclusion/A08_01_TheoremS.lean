/- Principal attachment: A8; location: Proof.
Used by the 33 anchors: A8.
Role: support of A8, imported by its link A08_03_Link. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# Theorem S and the core of Theorem 4.2.a

These declarations were in `T01_01_Foundation`; no other declaration of T01_01 uses them.
-/

open Complex TopologicalSpace

noncomputable section

namespace Topimatic

variable {ι : Type*}

/-! ## Theorem S and the core of Theorem 4.2.a -/

section Final1

section Signature
open Module

variable {R P : Type*} [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P]

/-- Conjugation on the indices of a finite, conjugation-stable set of zeros: `p = |R|` real
points `inl a` (fixed), and `r = |P|` pairs `inr (j, true) ↔ inr (j, false)` (swapped). -/
def sCj : R ⊕ (P × Bool) → R ⊕ (P × Bool)
  | Sum.inl a => Sum.inl a
  | Sum.inr q => Sum.inr (q.1, !q.2)

/-- The mirror `M`: `(M x)_ρ = x_{ρ̄}`. -/
def sMirror (x : R ⊕ (P × Bool) → ℂ) : R ⊕ (P × Bool) → ℂ := fun i => x (sCj i)

variable (R P) in
/-- `Fix J`, `J x = M x̄`: the real subspace `x_{ρ̄} = conj x_ρ`. -/
def sFix : Submodule ℝ (R ⊕ (P × Bool) → ℂ) where
  carrier := {x | ∀ i, x (sCj i) = star (x i)}
  add_mem' := by
    intro x y hx hy i
    simp only [Set.mem_setOf_eq] at hx hy
    simp [hx i, hy i]
  zero_mem' := by intro i; simp
  smul_mem' := by
    intro c x hx i
    simp only [Set.mem_setOf_eq] at hx
    simp only [Pi.smul_apply]
    rw [hx i]
    simp

/-- The form `Re ⟨x, M x⟩ = Re Σ_ρ conj(x_ρ) x_{ρ̄}`. -/
def sForm (x : R ⊕ (P × Bool) → ℂ) : ℝ := (∑ i, star (x i) * sMirror x i).re

/-- `‖x‖² = Σ_ρ |x_ρ|²`. -/
def sNorm (x : R ⊕ (P × Bool) → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] in
lemma sFix_inl {x : R ⊕ (P × Bool) → ℂ} (hx : x ∈ sFix R P) (a : R) :
    (x (Sum.inl a)).im = 0 := by
  have h := congrArg Complex.im (hx (Sum.inl a))
  simp only [sCj, Complex.star_def, Complex.conj_im] at h
  linarith

omit [Fintype R] [Fintype P] [DecidableEq R] [DecidableEq P] in
lemma sFix_inr {x : R ⊕ (P × Bool) → ℂ} (hx : x ∈ sFix R P) (j : P) :
    x (Sum.inr (j, false)) = star (x (Sum.inr (j, true))) := by
  have h := hx (Sum.inr (j, true))
  simpa [sCj] using h

omit [DecidableEq R] [DecidableEq P] in
/-- On `Fix J`, the form is the smoothed density `Re Σ x_ρ²` of Theorem M. -/
lemma sForm_eq_smoothedDensity {x : R ⊕ (P × Bool) → ℂ} (hx : x ∈ sFix R P) :
    sForm x = (∑ i, x i ^ 2).re := by
  unfold sForm sMirror
  rw [Complex.re_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hx i]
  simp [sq, Complex.mul_re]

omit [DecidableEq R] [DecidableEq P] in
/-- Expansion of the form on `Fix J`: a real point counts `x²`, a pair `2 (u² − v²)`. -/
lemma sForm_eq {x : R ⊕ (P × Bool) → ℂ} (hx : x ∈ sFix R P) :
    sForm x = ∑ a, (x (Sum.inl a)).re ^ 2
      + ∑ j, 2 * ((x (Sum.inr (j, true))).re ^ 2 - (x (Sum.inr (j, true))).im ^ 2) := by
  unfold sForm sMirror
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Complex.add_re, Complex.re_sum,
    Complex.re_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp [sCj, Complex.mul_re, sFix_inl hx a, sq]
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, sCj, Bool.not_true, Bool.not_false, sFix_inr hx j]
    simp [Complex.mul_re]
    ring

omit [DecidableEq R] [DecidableEq P] in
/-- Expansion of the norm on `Fix J`. -/
lemma sNorm_eq {x : R ⊕ (P × Bool) → ℂ} (hx : x ∈ sFix R P) :
    sNorm x = ∑ a, (x (Sum.inl a)).re ^ 2
      + ∑ j, 2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2) := by
  unfold sNorm
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Complex.sq_norm, Complex.normSq_apply, sFix_inl hx a]; ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, sFix_inr hx j, norm_star]
    rw [Complex.sq_norm, Complex.normSq_apply]; ring

omit [DecidableEq R] [DecidableEq P] in
lemma sNorm_nonneg (x : R ⊕ (P × Bool) → ℂ) : 0 ≤ sNorm x :=
  Finset.sum_nonneg fun _ _ => by positivity

omit [DecidableEq R] [DecidableEq P] in
lemma sNorm_pos {x : R ⊕ (P × Bool) → ℂ} (hx : x ≠ 0) : 0 < sNorm x := by
  rcases (sNorm_nonneg x).lt_or_eq with h | h
  · exact h
  · exfalso; apply hx
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => by positivity)).mp h.symm
    funext i
    have hi := this i (Finset.mem_univ i)
    simpa using hi

/-! ### Upper bounds: negative directions inject into `r` coordinates -/

/-- Imaginary parts at the pair representatives (`Fix J ∩ ran P₋` coordinates). -/
def sImP : (R ⊕ (P × Bool) → ℂ) →ₗ[ℝ] (P → ℝ) where
  toFun x j := (x (Sum.inr (j, true))).im
  map_add' x y := by funext j; simp
  map_smul' c x := by
    funext j
    show (c • x (Sum.inr (j, true))).im = c * (x (Sum.inr (j, true))).im
    exact Complex.smul_im c _

/-- Real parts at the real points and the pair representatives. -/
def sReP : (R ⊕ (P × Bool) → ℂ) →ₗ[ℝ] (R ⊕ P → ℝ) where
  toFun x s := (x (Sum.elim Sum.inl (fun j => Sum.inr (j, true)) s)).re
  map_add' x y := by funext s; simp
  map_smul' c x := by
    funext s
    show (c • x (Sum.elim Sum.inl (fun j => Sum.inr (j, true)) s)).re
      = c * (x (Sum.elim Sum.inl (fun j => Sum.inr (j, true)) s)).re
    exact Complex.smul_re c _

omit [DecidableEq R] [DecidableEq P] in
/-- **Negative index ≤ r.** If `f` maps `V` into `Fix J` and the form `v ↦ ⟨f v, M f v⟩` is
negative definite on `V`, then `dim V ≤ r`. -/
theorem sNeg_finrank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ)) (V : Submodule ℝ E)
    (hV : ∀ v ∈ V, f v ∈ sFix R P) (hneg : ∀ v ∈ V, v ≠ 0 → sForm (f v) < 0) :
    finrank ℝ V ≤ Fintype.card P := by
  have hinj : Function.Injective (sImP ∘ₗ f ∘ₗ V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hv0 : (v : E) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hneg v v.2 hv0
    have him : ∀ j, (f v (Sum.inr (j, true))).im = 0 := fun j => by
      simpa [sImP] using congrFun hv j
    rw [sForm_eq (hV v v.2)] at h1
    have : 0 ≤ ∑ a, (f v (Sum.inl a)).re ^ 2 + ∑ j, 2 * ((f v (Sum.inr (j, true))).re ^ 2
        - (f v (Sum.inr (j, true))).im ^ 2) := by
      apply add_nonneg (Finset.sum_nonneg fun _ _ => by positivity)
      exact Finset.sum_nonneg fun j _ => by
        rw [him j]; nlinarith [sq_nonneg (f v (Sum.inr (j, true))).re]
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

omit [DecidableEq R] [DecidableEq P] in
/-- **Positive index ≤ p + r.** -/
theorem sPos_finrank_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (f : E →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ)) (V : Submodule ℝ E)
    (hV : ∀ v ∈ V, f v ∈ sFix R P) (hpos : ∀ v ∈ V, v ≠ 0 → 0 < sForm (f v)) :
    finrank ℝ V ≤ Fintype.card R + Fintype.card P := by
  have hinj : Function.Injective (sReP ∘ₗ f ∘ₗ V.subtype) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hne
    have hv0 : (v : E) ≠ 0 := fun h => hne (Subtype.ext h)
    have h1 := hpos v v.2 hv0
    have hre1 : ∀ a, (f v (Sum.inl a)).re = 0 := fun a => by
      simpa [sReP] using congrFun hv (Sum.inl a)
    have hre2 : ∀ j, (f v (Sum.inr (j, true))).re = 0 := fun j => by
      simpa [sReP] using congrFun hv (Sum.inr j)
    rw [sForm_eq (hV v v.2)] at h1
    have : ∑ a, (f v (Sum.inl a)).re ^ 2 + ∑ j, 2 * ((f v (Sum.inr (j, true))).re ^ 2
        - (f v (Sum.inr (j, true))).im ^ 2) ≤ 0 := by
      apply add_nonpos (le_of_eq (Finset.sum_eq_zero fun a _ => by rw [hre1 a]; ring))
      exact Finset.sum_nonpos fun j _ => by
        rw [hre2 j]; nlinarith [sq_nonneg (f v (Sum.inr (j, true))).im]
    linarith
  have := LinearMap.finrank_le_finrank_of_injective hinj
  simpa using this

/-! ### The `±1` parts of `Fix J` on a conjugation-stable subset `Z₀` -/

/-- `ι₋`: the `−1` part on the pairs of `P₀`: `x_{(j,true)} = i t_j`, `x_{(j,false)} = −i t_j`. -/
def sIotaN (P₀ : Finset P) : (↥P₀ → ℝ) →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ) where
  toFun t i := Sum.elim (fun _ => 0)
    (fun q => if h : q.1 ∈ P₀ then (if q.2 then I else -I) * (t ⟨q.1, h⟩ : ℂ) else 0) i
  map_add' s t := by
    funext i; rcases i with a | ⟨j, b⟩
    · simp
    · by_cases h : j ∈ P₀ <;> cases b <;> simp [h] <;> ring
  map_smul' c t := by
    funext i; rcases i with a | ⟨j, b⟩
    · simp
    · by_cases h : j ∈ P₀ <;> cases b <;> simp [h] <;>
        exact (Complex.real_smul.trans (by ring)).symm

/-- `ι₊`: the `+1` part on `Z₀ = R₀ ∪ P₀`: real values, equal on both members of a pair. -/
def sIotaP (R₀ : Finset R) (P₀ : Finset P) : (↥R₀ ⊕ ↥P₀ → ℝ) →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ) where
  toFun t i := Sum.elim (fun a => if h : a ∈ R₀ then (t (Sum.inl ⟨a, h⟩) : ℂ) else 0)
    (fun q => if h : q.1 ∈ P₀ then (t (Sum.inr ⟨q.1, h⟩) : ℂ) else 0) i
  map_add' s t := by
    funext i; rcases i with a | ⟨j, b⟩
    · by_cases h : a ∈ R₀ <;> simp [h]
    · by_cases h : j ∈ P₀ <;> simp [h]
  map_smul' c t := by
    funext i; rcases i with a | ⟨j, b⟩
    · by_cases h : a ∈ R₀ <;> simp [h]; exact (Complex.real_smul.trans (by ring)).symm
    · by_cases h : j ∈ P₀ <;> simp [h]; exact (Complex.real_smul.trans (by ring)).symm

omit [Fintype R] [Fintype P] [DecidableEq R] in
lemma sIotaN_inl (P₀ : Finset P) (t : ↥P₀ → ℝ) (a : R) :
    sIotaN (R := R) P₀ t (Sum.inl a) = 0 := by simp [sIotaN]

omit [Fintype R] [Fintype P] [DecidableEq R] in
lemma sIotaN_true (P₀ : Finset P) (t : ↥P₀ → ℝ) (j : P) (h : j ∈ P₀) :
    sIotaN (R := R) P₀ t (Sum.inr (j, true)) = I * (t ⟨j, h⟩ : ℂ) := by simp [sIotaN, h]

omit [Fintype R] [Fintype P] [DecidableEq R] in
lemma sIotaN_out (P₀ : Finset P) (t : ↥P₀ → ℝ) (j : P) (h : j ∉ P₀) (b : Bool) :
    sIotaN (R := R) P₀ t (Sum.inr (j, b)) = 0 := by simp [sIotaN, h]

omit [Fintype R] [Fintype P] [DecidableEq R] in
lemma sIotaN_mem (P₀ : Finset P) (t : ↥P₀ → ℝ) : sIotaN (R := R) P₀ t ∈ sFix R P := by
  intro i; rcases i with a | ⟨j, b⟩
  · simp [sIotaN, sCj]
  · by_cases h : j ∈ P₀ <;> cases b <;> simp [sIotaN, sCj, h]

omit [Fintype R] [Fintype P] [DecidableEq R] in
lemma sIotaN_inj (P₀ : Finset P) : Function.Injective (sIotaN (R := R) P₀) := by
  rw [injective_iff_map_eq_zero]
  intro t ht; funext ⟨j, h⟩
  have := congrFun ht (Sum.inr (j, true))
  rw [sIotaN_true P₀ t j h] at this
  simpa using this

omit [Fintype R] [Fintype P] in
lemma sIotaP_inl (R₀ : Finset R) (P₀ : Finset P) (t : ↥R₀ ⊕ ↥P₀ → ℝ) (a : R) (h : a ∉ R₀) :
    sIotaP R₀ P₀ t (Sum.inl a) = 0 := by simp [sIotaP, h]

omit [Fintype R] [Fintype P] in
lemma sIotaP_out (R₀ : Finset R) (P₀ : Finset P) (t : ↥R₀ ⊕ ↥P₀ → ℝ) (j : P) (h : j ∉ P₀)
    (b : Bool) : sIotaP R₀ P₀ t (Sum.inr (j, b)) = 0 := by simp [sIotaP, h]

omit [Fintype R] [Fintype P] in
lemma sIotaP_true_im (R₀ : Finset R) (P₀ : Finset P) (t : ↥R₀ ⊕ ↥P₀ → ℝ) (j : P) :
    (sIotaP R₀ P₀ t (Sum.inr (j, true))).im = 0 := by
  by_cases h : j ∈ P₀ <;> simp [sIotaP, h]

omit [Fintype R] [Fintype P] in
lemma sIotaP_mem (R₀ : Finset R) (P₀ : Finset P) (t : ↥R₀ ⊕ ↥P₀ → ℝ) :
    sIotaP R₀ P₀ t ∈ sFix R P := by
  intro i; rcases i with a | ⟨j, b⟩
  · by_cases h : a ∈ R₀ <;> simp [sIotaP, sCj, h]
  · by_cases h : j ∈ P₀ <;> simp [sIotaP, sCj, h]

omit [Fintype R] [Fintype P] in
lemma sIotaP_inj (R₀ : Finset R) (P₀ : Finset P) : Function.Injective (sIotaP R₀ P₀) := by
  rw [injective_iff_map_eq_zero]
  intro t ht; funext s
  rcases s with ⟨a, h⟩ | ⟨j, h⟩
  · have := congrFun ht (Sum.inl a)
    simpa [sIotaP, h] using this
  · have := congrFun ht (Sum.inr (j, true))
    simpa [sIotaP, h] using this

/-- Membership in `Z₀ = R₀ ∪ (P₀ × Bool)` (stable under conjugation by construction). -/
def sInZ (R₀ : Finset R) (P₀ : Finset P) (i : R ⊕ (P × Bool)) : Bool :=
  Sum.elim (fun a => decide (a ∈ R₀)) (fun q => decide (q.1 ∈ P₀)) i

/-- The coordinate projection `P₀` onto `Z₀`. -/
def sInP (R₀ : Finset R) (P₀ : Finset P) :
    (R ⊕ (P × Bool) → ℂ) →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ) where
  toFun x i := if sInZ R₀ P₀ i then x i else 0
  map_add' x y := by funext i; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' c x := by funext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

omit [Fintype R] [Fintype P] in
lemma sInP_inl (R₀ : Finset R) (P₀ : Finset P) (x : R ⊕ (P × Bool) → ℂ) (a : R) :
    sInP R₀ P₀ x (Sum.inl a) = if a ∈ R₀ then x (Sum.inl a) else 0 := by
  simp [sInP, sInZ]

omit [Fintype R] [Fintype P] in
lemma sInP_inr (R₀ : Finset R) (P₀ : Finset P) (x : R ⊕ (P × Bool) → ℂ) (j : P) (b : Bool) :
    sInP R₀ P₀ x (Sum.inr (j, b)) = if j ∈ P₀ then x (Sum.inr (j, b)) else 0 := by
  simp [sInP, sInZ]

omit [Fintype R] [Fintype P] in
lemma sOut_inl (R₀ : Finset R) (P₀ : Finset P) (x : R ⊕ (P × Bool) → ℂ) (a : R) :
    (x - sInP R₀ P₀ x) (Sum.inl a) = if a ∈ R₀ then 0 else x (Sum.inl a) := by
  rw [Pi.sub_apply, sInP_inl]; split_ifs <;> simp

omit [Fintype R] [Fintype P] in
lemma sOut_inr (R₀ : Finset R) (P₀ : Finset P) (x : R ⊕ (P × Bool) → ℂ) (j : P) (b : Bool) :
    (x - sInP R₀ P₀ x) (Sum.inr (j, b)) = if j ∈ P₀ then 0 else x (Sum.inr (j, b)) := by
  rw [Pi.sub_apply, sInP_inr]; split_ifs <;> simp

omit [Fintype R] [Fintype P] in
lemma sOut_mem (R₀ : Finset R) (P₀ : Finset P) {x : R ⊕ (P × Bool) → ℂ} (hx : x ∈ sFix R P) :
    x - sInP R₀ P₀ x ∈ sFix R P := by
  intro i
  have := hx i
  rcases i with a | ⟨j, b⟩
  · simp only [sCj] at this ⊢
    rw [sOut_inl]; split_ifs
    · simp
    · exact this
  · simp only [sCj] at this ⊢
    rw [sOut_inr, sOut_inr]; split_ifs
    · simp
    · exact this

/-- `‖(1 − P₀) x‖²` on `Fix J`. -/
lemma sNorm_out (R₀ : Finset R) (P₀ : Finset P) {x : R ⊕ (P × Bool) → ℂ}
    (hx : x ∈ sFix R P) :
    sNorm (x - sInP R₀ P₀ x) = ∑ a, (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2)
      + ∑ j, (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)) := by
  rw [sNorm_eq (sOut_mem R₀ P₀ hx)]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [sOut_inl]; split_ifs <;> simp
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [sOut_inr]; split_ifs <;> simp

/-- On the `−1` part over `Z₀`: `⟨x, Mx⟩ ≤ −‖x‖² + 2‖(1 − P₀)x‖²`. -/
lemma sForm_le_minus (R₀ : Finset R) (P₀ : Finset P) {x : R ⊕ (P × Bool) → ℂ}
    (hx : x ∈ sFix R P) (h1 : ∀ a ∈ R₀, x (Sum.inl a) = 0)
    (h2 : ∀ j ∈ P₀, (x (Sum.inr (j, true))).re = 0) :
    sForm x ≤ -sNorm x + 2 * sNorm (x - sInP R₀ P₀ x) := by
  rw [sForm_eq hx, sNorm_eq hx, sNorm_out R₀ P₀ hx]
  have hR : ∑ a, (x (Sum.inl a)).re ^ 2 ≤ ∑ a, (-((x (Sum.inl a)).re ^ 2)
      + 2 * (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2)) :=
    Finset.sum_le_sum fun a _ => by
      by_cases ha : a ∈ R₀
      · rw [if_pos ha, h1 a ha]; simp
      · rw [if_neg ha]; linarith
  have hP : ∑ j, 2 * ((x (Sum.inr (j, true))).re ^ 2 - (x (Sum.inr (j, true))).im ^ 2)
      ≤ ∑ j, (-(2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2))
        + 2 * (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2))) :=
    Finset.sum_le_sum fun j _ => by
      by_cases hj : j ∈ P₀
      · rw [if_pos hj, h2 j hj]; linarith
      · rw [if_neg hj]; nlinarith [sq_nonneg (x (Sum.inr (j, true))).im]
  have eR : ∑ a, (-((x (Sum.inl a)).re ^ 2)
      + 2 * (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2))
      = -∑ a, (x (Sum.inl a)).re ^ 2 + 2 * ∑ a, (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  have eP : ∑ j, (-(2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2))
        + 2 * (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)))
      = -∑ j, 2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)
        + 2 * ∑ j, (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, Finset.mul_sum]
  linarith

/-- On the `+1` part over `Z₀`: `⟨x, Mx⟩ ≥ ‖x‖² − 2‖(1 − P₀)x‖²`. -/
lemma sForm_ge_plus (R₀ : Finset R) (P₀ : Finset P) {x : R ⊕ (P × Bool) → ℂ}
    (hx : x ∈ sFix R P) (h2 : ∀ j ∈ P₀, (x (Sum.inr (j, true))).im = 0) :
    sNorm x - 2 * sNorm (x - sInP R₀ P₀ x) ≤ sForm x := by
  rw [sForm_eq hx, sNorm_eq hx, sNorm_out R₀ P₀ hx]
  have hR : ∑ a, ((x (Sum.inl a)).re ^ 2
      - 2 * (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2)) ≤ ∑ a, (x (Sum.inl a)).re ^ 2 :=
    Finset.sum_le_sum fun a _ => by
      by_cases ha : a ∈ R₀
      · rw [if_pos ha]; simp
      · rw [if_neg ha]; nlinarith [sq_nonneg (x (Sum.inl a)).re]
  have hP : ∑ j, (2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)
        - 2 * (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)))
      ≤ ∑ j, 2 * ((x (Sum.inr (j, true))).re ^ 2 - (x (Sum.inr (j, true))).im ^ 2) :=
    Finset.sum_le_sum fun j _ => by
      by_cases hj : j ∈ P₀
      · rw [if_pos hj, h2 j hj]; linarith
      · rw [if_neg hj]; nlinarith [sq_nonneg (x (Sum.inr (j, true))).re]
  have eR : ∑ a, ((x (Sum.inl a)).re ^ 2
      - 2 * (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2))
      = ∑ a, (x (Sum.inl a)).re ^ 2 - 2 * ∑ a, (if a ∈ R₀ then 0 else (x (Sum.inl a)).re ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  have eP : ∑ j, (2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)
        - 2 * (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)))
      = ∑ j, 2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)
        - 2 * ∑ j, (if j ∈ P₀ then 0 else
          2 * ((x (Sum.inr (j, true))).re ^ 2 + (x (Sum.inr (j, true))).im ^ 2)) := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  linarith

/-! ### A linear section over a complement of the kernel -/

lemma exists_section {E F D : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F]
    [Module ℝ F] [AddCommGroup D] [Module ℝ D]
    (L : E →ₗ[ℝ] F) (U' : Submodule ℝ E) (hU : IsCompl U' (LinearMap.ker L))
    (j : D →ₗ[ℝ] F) (hj : Function.Injective j) (hmem : ∀ d, ∃ v, L v = j d) :
    ∃ V : Submodule ℝ E, V ≤ U' ∧ finrank ℝ V = finrank ℝ D ∧
      ∀ v ∈ V, ∃ d, L v = j d := by
  set L' := L ∘ₗ U'.subtype with hL'
  have hinj : Function.Injective L' := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    have h : (u : E) ∈ U' ⊓ LinearMap.ker L := ⟨u.2, hu⟩
    rw [hU.inf_eq_bot] at h
    exact Subtype.ext ((Submodule.mem_bot ℝ).mp h)
  have hrange : ∀ d, j d ∈ LinearMap.range L' := by
    intro d
    obtain ⟨v, hv⟩ := hmem d
    have hv' : v ∈ U' ⊔ LinearMap.ker L := by rw [hU.sup_eq_top]; trivial
    obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.mp hv'
    refine ⟨⟨u, hu⟩, ?_⟩
    rw [← hv, map_add, LinearMap.mem_ker.mp hk, add_zero]
    rfl
  let e := LinearEquiv.ofInjective L' hinj
  let T : D →ₗ[ℝ] E :=
    U'.subtype ∘ₗ (e.symm : LinearMap.range L' →ₗ[ℝ] U') ∘ₗ
      LinearMap.codRestrict (LinearMap.range L') j hrange
  have hT : Function.Injective T := by
    refine Subtype.val_injective.comp (e.symm.injective.comp ?_)
    intro a b h
    exact hj (congrArg Subtype.val h)
  refine ⟨LinearMap.range T, ?_, LinearMap.finrank_range_of_inj hT, ?_⟩
  · rintro _ ⟨d, rfl⟩; exact (e.symm _).2
  · rintro _ ⟨d, rfl⟩
    refine ⟨d, ?_⟩
    have h := e.apply_symm_apply ⟨j d, hrange d⟩
    have h2 := congrArg Subtype.val h
    rw [LinearEquiv.ofInjective_apply] at h2
    exact h2

/-! ### Theorem S (finite model): the signature of `⟨x, Mx⟩` on `Fix J` is `(p + r, r)` -/

/-- **Theorem S, negative index.** The largest dimension of a subspace of `Fix J` on which
`x ↦ Re⟨x, Mx⟩` is negative definite is `r`, the number of conjugate pairs. -/
theorem theoremS_neg :
    IsGreatest {d | ∃ V : Submodule ℝ (R ⊕ (P × Bool) → ℂ), V ≤ sFix R P ∧
      (∀ x ∈ V, x ≠ 0 → sForm x < 0) ∧ finrank ℝ V = d} (Fintype.card P) := by
  refine ⟨⟨LinearMap.range (sIotaN (R := R) (Finset.univ : Finset P)), ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact sIotaN_mem _ t
  · rintro _ ⟨t, rfl⟩ hne
    have h := sForm_le_minus (Finset.univ : Finset R) Finset.univ (sIotaN_mem _ t)
      (fun a _ => sIotaN_inl _ t a) (fun j hj => by rw [sIotaN_true _ t j hj]; simp)
    have hz : sIotaN (R := R) Finset.univ t
        - sInP Finset.univ Finset.univ (sIotaN Finset.univ t) = 0 := by
      funext i; rcases i with a | ⟨j, b⟩
      · rw [sOut_inl]; simp
      · rw [sOut_inr]; simp
    rw [hz] at h
    have h0 : sNorm (0 : R ⊕ (P × Bool) → ℂ) = 0 := by simp [sNorm]
    have := sNorm_pos hne
    linarith
  · rw [LinearMap.finrank_range_of_inj (sIotaN_inj _)]; simp
  · rintro d ⟨V, hV, hneg, rfl⟩
    exact sNeg_finrank_le LinearMap.id V (fun v hv => hV hv) hneg

/-- **Theorem S, positive index.** The largest dimension of a subspace of `Fix J` on which
`x ↦ Re⟨x, Mx⟩` is positive definite is `p + r`. -/
theorem theoremS_pos :
    IsGreatest {d | ∃ V : Submodule ℝ (R ⊕ (P × Bool) → ℂ), V ≤ sFix R P ∧
      (∀ x ∈ V, x ≠ 0 → 0 < sForm x) ∧ finrank ℝ V = d}
      (Fintype.card R + Fintype.card P) := by
  refine ⟨⟨LinearMap.range (sIotaP (Finset.univ : Finset R) (Finset.univ : Finset P)),
    ?_, ?_, ?_⟩, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact sIotaP_mem _ _ t
  · rintro _ ⟨t, rfl⟩ hne
    have h := sForm_ge_plus (Finset.univ : Finset R) Finset.univ (sIotaP_mem _ _ t)
      (fun j _ => sIotaP_true_im _ _ t j)
    have hz : sIotaP Finset.univ Finset.univ t
        - sInP Finset.univ Finset.univ (sIotaP Finset.univ Finset.univ t) = 0 := by
      funext i; rcases i with a | ⟨j, b⟩
      · rw [sOut_inl]; simp
      · rw [sOut_inr]; simp
    rw [hz] at h
    have h0 : sNorm (0 : R ⊕ (P × Bool) → ℂ) = 0 := by simp [sNorm]
    have := sNorm_pos hne
    linarith
  · rw [LinearMap.finrank_range_of_inj (sIotaP_inj _ _)]; simp
  · rintro d ⟨V, hV, hpos, rfl⟩
    exact sPos_finrank_le LinearMap.id V (fun v hv => hV hv) hpos

/-! ### Theorem 4.2.a (rigidity ±1, finite) -/

section Rigidity

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **4.2.a, the count near `−1`.** `Z₀ = R₀ ∪ (P₀ × Bool)` (`p₀ = |R₀|` real points,
`r₀ = |P₀|` pairs), `P₀A` surjective onto `Fix J` restricted to `Z₀`, `U'` a complement of
`ker P₀A`, `‖(1 − P₀)Av‖² ≤ ε ‖Av‖²` on `U'`. Then there is an `r₀`-dimensional subspace of `U'`
on which the Rayleigh quotient is `≤ −1 + 2ε`. -/
theorem rigidity_minus (A : E →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ)) (hA : ∀ v, A v ∈ sFix R P)
    (R₀ : Finset R) (P₀ : Finset P)
    (hsurj : ∀ y ∈ sFix R P, (∀ i, sInZ R₀ P₀ i = false → y i = 0) →
      ∃ v, sInP R₀ P₀ (A v) = y)
    (U' : Submodule ℝ E) (hU : IsCompl U' (LinearMap.ker (sInP R₀ P₀ ∘ₗ A)))
    (ε : ℝ) (hε : ∀ v ∈ U', sNorm (A v - sInP R₀ P₀ (A v)) ≤ ε * sNorm (A v)) :
    ∃ V : Submodule ℝ E, V ≤ U' ∧ finrank ℝ V = P₀.card ∧
      ∀ v ∈ V, sForm (A v) ≤ (-1 + 2 * ε) * sNorm (A v) := by
  have hmem : ∀ t, ∃ v, (sInP R₀ P₀ ∘ₗ A) v = sIotaN (R := R) P₀ t := by
    intro t
    refine hsurj _ (sIotaN_mem P₀ t) ?_
    intro i hi
    rcases i with a | ⟨j, b⟩
    · exact sIotaN_inl P₀ t a
    · have hj : j ∉ P₀ := by simpa [sInZ] using hi
      exact sIotaN_out P₀ t j hj b
  obtain ⟨V, hVU, hdim, hV⟩ := exists_section _ U' hU (sIotaN (R := R) P₀) (sIotaN_inj P₀) hmem
  refine ⟨V, hVU, by rw [hdim]; simp, fun v hv => ?_⟩
  obtain ⟨t, ht⟩ := hV v hv
  have ht' : sInP R₀ P₀ (A v) = sIotaN P₀ t := ht
  have h1 : ∀ a ∈ R₀, A v (Sum.inl a) = 0 := by
    intro a ha
    have := congrFun ht' (Sum.inl a)
    rw [sInP_inl, if_pos ha, sIotaN_inl] at this
    exact this
  have h2 : ∀ j ∈ P₀, (A v (Sum.inr (j, true))).re = 0 := by
    intro j hj
    have := congrFun ht' (Sum.inr (j, true))
    rw [sInP_inr, if_pos hj, sIotaN_true P₀ t j hj] at this
    rw [this]; simp
  have key := sForm_le_minus R₀ P₀ (hA v) h1 h2
  have := hε v (hVU hv)
  calc sForm (A v) ≤ -sNorm (A v) + 2 * sNorm (A v - sInP R₀ P₀ (A v)) := key
    _ ≤ -sNorm (A v) + 2 * (ε * sNorm (A v)) := by linarith
    _ = (-1 + 2 * ε) * sNorm (A v) := by ring

/-- **4.2.a, the count near `+1`.** Same hypotheses: there is a `(p₀ + r₀)`-dimensional
subspace of `U'` on which the Rayleigh quotient is `≥ 1 − 2ε`. -/
theorem rigidity_plus (A : E →ₗ[ℝ] (R ⊕ (P × Bool) → ℂ)) (hA : ∀ v, A v ∈ sFix R P)
    (R₀ : Finset R) (P₀ : Finset P)
    (hsurj : ∀ y ∈ sFix R P, (∀ i, sInZ R₀ P₀ i = false → y i = 0) →
      ∃ v, sInP R₀ P₀ (A v) = y)
    (U' : Submodule ℝ E) (hU : IsCompl U' (LinearMap.ker (sInP R₀ P₀ ∘ₗ A)))
    (ε : ℝ) (hε : ∀ v ∈ U', sNorm (A v - sInP R₀ P₀ (A v)) ≤ ε * sNorm (A v)) :
    ∃ V : Submodule ℝ E, V ≤ U' ∧ finrank ℝ V = R₀.card + P₀.card ∧
      ∀ v ∈ V, (1 - 2 * ε) * sNorm (A v) ≤ sForm (A v) := by
  have hmem : ∀ t, ∃ v, (sInP R₀ P₀ ∘ₗ A) v = sIotaP R₀ P₀ t := by
    intro t
    refine hsurj _ (sIotaP_mem R₀ P₀ t) ?_
    intro i hi
    rcases i with a | ⟨j, b⟩
    · have ha : a ∉ R₀ := by simpa [sInZ] using hi
      exact sIotaP_inl R₀ P₀ t a ha
    · have hj : j ∉ P₀ := by simpa [sInZ] using hi
      exact sIotaP_out R₀ P₀ t j hj b
  obtain ⟨V, hVU, hdim, hV⟩ := exists_section _ U' hU (sIotaP R₀ P₀) (sIotaP_inj R₀ P₀) hmem
  refine ⟨V, hVU, by rw [hdim]; simp, fun v hv => ?_⟩
  obtain ⟨t, ht⟩ := hV v hv
  have ht' : sInP R₀ P₀ (A v) = sIotaP R₀ P₀ t := ht
  have h2 : ∀ j ∈ P₀, (A v (Sum.inr (j, true))).im = 0 := by
    intro j hj
    have := congrFun ht' (Sum.inr (j, true))
    rw [sInP_inr, if_pos hj] at this
    rw [this]; exact sIotaP_true_im R₀ P₀ t j
  have key := sForm_ge_plus R₀ P₀ (hA v) h2
  have := hε v (hVU hv)
  calc (1 - 2 * ε) * sNorm (A v) = sNorm (A v) - 2 * (ε * sNorm (A v)) := by ring
    _ ≤ sNorm (A v) - 2 * sNorm (A v - sInP R₀ P₀ (A v)) := by linarith
    _ ≤ sForm (A v) := key

end Rigidity

/-! ### The translate matrix `A_ρk = g_S(γ_ρ − c_k)` satisfies the hypothesis `A v ∈ Fix J` -/

end Signature

end Final1

end Topimatic
