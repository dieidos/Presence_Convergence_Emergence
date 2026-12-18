/- Principal attachment: A15; location: Proof.
Used by the 33 anchors: T1. -/
import Proof.«7_The_E_cycle».«74_Band_squares».T12_02_SchurBounds

/-!
# T12, alignment of the best squares with the article

What `T12_02_SchurBounds.lean` leaves between its statements and the text of Proposition 7.4.a, the pivot lemmas
and the accompanying observations (T15).

* `pd_pivots_pos`, `pd_iff_pivots`: pivot lemma (iii), positive definite iff positive pivots.
* `lastSchurComplement_inv`: pivot lemma (i), with `Matrix` inverse.
* `schur_lamMin`: the Schur bound, with Mathlib's smallest eigenvalue.
* `ldlt_at_lamMin`: the blocks of `B − τ* I` are its `LDLᵀ` columns, on windows inside the `n` wheels.
* `ldlState_interface`: the state of the elimination has size `(b − 1) × (b − 1)`.
* `rest_spectral`, `certificate_trunc_*`: the certificate observation (T15), truncation and three norms.

No `sorry`, no `axiom`, no hypothesis other than the frame of each statement.
-/

noncomputable section

namespace Topimatic
namespace BandAlign

open Finset Matrix
open Topimatic.BandSchur

/-! ## pivot lemma (iii) -/

/-- On a positive definite form, every pivot is positive, in any order. -/
theorem pd_pivots_pos (l : List ℕ) : ∀ (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (μ : ℝ), 0 < μ → l.Nodup →
    (∀ e ∈ l, e ∈ G) → (∀ x, μ * ∑ i ∈ G, x i ^ 2 ≤ qf G M x) → PivotsPos M l := by
  induction l with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons e l ih =>
    intro G M μ hμ hnd hl hlow
    have he : e ∈ G := hl e (by simp)
    have hee : μ ≤ M e e := by
      have := hlow (fun a => if a = e then 1 else 0)
      rwa [sum_single G e he, mul_one, qf_single G M e he] at this
    have hp : 0 < M e e := lt_of_lt_of_le hμ hee
    refine ⟨hp, ?_⟩
    have heN : e ∉ l := (List.nodup_cons.mp hnd).1
    have hS := elim_schur [e] G M (by simp) (by simpa using he) ⟨hp.ne', trivial⟩
    have hE : ([e] : List ℕ).toFinset ⊆ G := by simpa using he
    refine ih (G.erase e) (pivotStep M e) μ hμ (List.nodup_cons.mp hnd).2
      (fun a ha => mem_erase.mpr ⟨fun h => heN (h ▸ ha), hl a (by simp [ha])⟩) fun x => ?_
    have := schur_bound G M _ _ hE hS.1 hS.2 μ hμ.le hlow x
    rwa [sdiff_single] at this

/-- **pivot lemma (iii).** A symmetric form on `n ≥ 1` wheels is positive definite iff every pivot
is positive, along any order of all the wheels. -/
theorem pd_iff_pivots (n : ℕ) (hn : 0 < n) (M : ℕ → ℕ → ℝ) (hsym : ∀ i j, M i j = M j i)
    (l : List ℕ) (hnd : l.Nodup) (hl : l.toFinset = range n) :
    (∀ x, (∃ i ∈ range n, x i ≠ 0) → 0 < qf (range n) M x) ↔ PivotsPos M l := by
  constructor
  · intro hpd
    obtain ⟨lam, hlow, x, hx, hq⟩ := exists_rayleigh_min n hn M
    have hne : ∃ i ∈ range n, x i ≠ 0 := by
      by_contra hc
      push Not at hc
      have : ∑ i ∈ range n, x i ^ 2 = 0 := sum_eq_zero fun i hi => by rw [hc i hi]; ring
      linarith
    have hpos : 0 < lam * ∑ i ∈ range n, x i ^ 2 := by
      rw [← hq]; exact hpd x hne
    have hlam : 0 < lam := by
      by_contra hc
      have hc' : lam ≤ 0 := not_lt.mp hc
      nlinarith
    exact pd_pivots_pos l (range n) M lam hlam hnd
      (fun e he => hl ▸ List.mem_toFinset.mpr he) hlow
  · exact fun hp => pd_of_pivots l (range n) M hnd hl hsym hp


/-! ## pivot lemma (i), with the inverse -/

/-- **pivot lemma (i).** The last pivot is `1/(M⁻¹)_ℓℓ`, for any order of the other wheels with nonzero pivots. -/
theorem lastSchurComplement_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (hdet : IsUnit A.det)
    (B : ℕ → ℕ → ℝ) (hAB : ∀ i j : Fin n, A i j = B i j) (ℓ : Fin n) (l : List ℕ) (hnd : l.Nodup)
    (hl : l.toFinset = (range n).erase ℓ) (hp : PivotsNe B l) :
    elim B l ℓ ℓ = 1 / A⁻¹ ℓ ℓ := by
  set w : ℕ → ℝ := fun a => if h : a < n then A⁻¹ ⟨a, h⟩ ℓ else 0 with hw
  have hmul := Matrix.mul_nonsing_inv A hdet
  have happ : ∀ i : Fin n, app (range n) B w i = if i = ℓ then 1 else 0 := by
    intro i
    have h1 : (A * A⁻¹) i ℓ = if i = ℓ then 1 else 0 := by
      rw [hmul, Matrix.one_apply]
    rw [← h1, Matrix.mul_apply]
    unfold app
    rw [sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [hAB]
    simp [hw]
  have hℓ : (ℓ : ℕ) ∈ range n := mem_range.mpr ℓ.2
  have h1 : app (range n) B w ℓ = 1 := by rw [happ ℓ, if_pos rfl]
  have h0 : ∀ i ∈ (range n).erase (ℓ : ℕ), app (range n) B w i = 0 := by
    intro i hi
    have hin : i < n := mem_range.mp (mem_erase.mp hi).2
    have hne : (⟨i, hin⟩ : Fin n) ≠ ℓ := fun h => (mem_erase.mp hi).1 (by rw [← h])
    have := happ ⟨i, hin⟩
    rw [if_neg hne] at this
    exact this
  have hb := lastSchurComplement (range n) B ℓ hℓ l hnd hl hp w h1 h0
  have hwℓ : w ℓ = A⁻¹ ℓ ℓ := by simp [hw]
  rw [hwℓ] at hb
  have hw0 : A⁻¹ ℓ ℓ ≠ 0 := fun h => by
    rw [h, mul_zero] at hb
    exact zero_ne_one hb
  exact eq_div_of_mul_eq hw0 hb

/-! ## three-pivot lemma -/


/-! ## Proposition 7.4.a -/

section Eigen
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- **The Schur bound, with Mathlib's smallest eigenvalue.** If `B ≻ 0`, every complement, in any
order, keeps `λ_min(B)` as a Rayleigh lower bound. -/
theorem schur_lamMin (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (B : ℕ → ℕ → ℝ)
    (hAB : ∀ i j : Fin n, A i j = B i j) (hpd : 0 < lamMin A hA) (l : List ℕ) (hnd : l.Nodup)
    (hl : ∀ e ∈ l, e ∈ range n) (y : ℕ → ℝ) :
    lamMin A hA * ∑ i ∈ range n \ l.toFinset, y i ^ 2 ≤ qf (range n \ l.toFinset) (elim B l) y :=
  schur_any_order (range n) B (lamMin A hA) hpd l hnd hl (fun x => rayleigh_low A hA B hAB x) y

omit [NeZero n] in
/-- **Proposition 7.4.a, the blocks at `τ*`.** The columns of `LDLᵀ` of `B − λ_min(B) I`, cut to the
`n` wheels, are positive blocks on windows contained in the `n` wheels, and sum to the form; a zero
pivot gives no term. -/
theorem ldlt_at_lamMin (b : ℕ) (hb : 0 < b) (hn : b ≤ n) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (B : ℕ → ℕ → ℝ) (hAB : ∀ i j : Fin n, A i j = B i j)
    (hsymm : ∀ i j, B i j = B j i) (hband : ∀ i j, i + b ≤ j → B i j = 0) :
    let M : ℕ → ℕ → ℝ := fun i j => B i j - lamMin A hA * (if i = j then 1 else 0)
    let C : ℕ → ℕ → ℕ → ℝ := fun k i j => if i < n ∧ j < n then ldlTerm M k i j else 0
    (∀ k < n, IsBlockB b (min k (n - b)) (C k) ∧ min k (n - b) + b ≤ n) ∧
    (∀ i < n, ∀ j < n, M i j = ∑ k ∈ range n, C k i j) ∧
    (∀ k < n, ldlState M k k k = 0 → ∀ i j, C k i j = 0) := by
  intro M C
  have hsM : ∀ i j, M i j = M j i := fun i j => by
    simp only [M]; rw [hsymm i j]; by_cases hij : i = j <;> simp [hij, eq_comm]
  have hbM : ∀ i j, i + b ≤ j → M i j = 0 := fun i j hij => by
    simp only [M]; rw [hband i j hij, if_neg (by omega)]; ring
  have hpM : ∀ x, 0 ≤ qform n M x := fun x => by
    have e : qform n M x = _ := qform_shift n B (lamMin A hA) x
    rw [e]; linarith [rayleigh_low A hA B hAB x]
  obtain ⟨h1, h2⟩ := ldlt_blocks b n M hsM hbM hpM
  have hpsd' : ∀ x, 0 ≤ qf (Ico 0 n) M x := fun x => by rw [← qform_eq_qf]; exact hpM x
  obtain ⟨-, -, h0, -⟩ := ldlt_explicit b n M hsM hbM hpsd'
  refine ⟨fun k hk => ⟨⟨fun i j h => ?_, (h1 k hk).2⟩, by omega⟩, h2, fun k hk hz i j => ?_⟩
  · have hij : i < n ∧ j < n := by
      by_contra hc
      exact h (by simp only [C]; rw [if_neg hc])
    have := (h1 k hk).1 i j h
    omega
  · simp only [C]
    by_cases hij : i < n ∧ j < n
    · rw [if_pos hij]; exact h0 k hk hz i j hij.1 hij.2
    · rw [if_neg hij]

end Eigen

/-! ## the band observation (T15) -/

/-- **The state has size `(b − 1) × (b − 1)`.** After the columns `0, …, k − 1`, an entry on a wheel
`≥ k + b − 1` is still the entry of the form: the elimination only remembers the wheels
`k, …, k + b − 2`. (The rows below `k` vanish: `ldl_invariant`.) -/
theorem ldlState_interface (b n : ℕ) (M : ℕ → ℕ → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hband : ∀ i j, i + b ≤ j → M i j = 0) (hpsd : ∀ x, 0 ≤ qf (Ico 0 n) M x) (k : ℕ) (hk : k ≤ n)
    (r s : ℕ) (hr : r < n) (hs : s < n) (h : k + b ≤ r + 1 ∨ k + b ≤ s + 1) :
    ldlState M k r s = M r s := by
  obtain ⟨-, -, -, hsupp⟩ := ldlt_explicit b n M hsym hband hpsd
  have h0 : ∑ c ∈ range k, ldlTerm M c r s = 0 := by
    refine sum_eq_zero fun c hc => ?_
    have hck := mem_range.mp hc
    by_contra hne
    have := hsupp c (by omega) r s hr hs hne
    omega
  have := ldl_identity M k r s
  rw [h0, zero_add] at this
  exact this.symm


/-! ## the certificate observation (T15) -/

/-- The truncation of `W` to `|i − j| < b`. -/
def trunc (b : ℕ) (W : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  if i + b ≤ j ∨ j + b ≤ i then 0 else W i j

lemma trunc_symm (b : ℕ) (W : ℕ → ℕ → ℝ) (hW : ∀ i j, W i j = W j i) (i j : ℕ) :
    trunc b W i j = trunc b W j i := by
  unfold trunc
  by_cases h : i + b ≤ j ∨ j + b ≤ i
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm), hW]

lemma trunc_band (b : ℕ) (W : ℕ → ℕ → ℝ) (i j : ℕ) (h : i + b ≤ j) : trunc b W i j = 0 := by
  unfold trunc
  exact if_pos (Or.inl h)

section Certificates
variable {n : ℕ} [NeZero n]

omit [NeZero n] in
/-- The rest, bounded by the spectral norm, read on its two extreme eigenvalues. -/
theorem rest_spectral (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (R : ℕ → ℕ → ℝ)
    (hAR : ∀ i j : Fin n, A i j = R i j) (r : ℝ) (h1 : -r ≤ lamMin A hA)
    (h2 : -r ≤ lamMin (-A) hA.neg) (x : ℕ → ℝ) :
    |qform n R x| ≤ r * ∑ i ∈ range n, x i ^ 2 := by
  have hnn : 0 ≤ ∑ i ∈ range n, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hlo := rayleigh_low A hA R hAR x
  have hhi := rayleigh_low (-A) hA.neg (fun i j => - R i j)
    (fun i j => by simp [hAR]) x
  have hneg : qform n (fun i j => - R i j) x = - qform n R x := by
    unfold qform
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [hneg] at hhi
  have a1 := mul_le_mul_of_nonneg_right h1 hnn
  have a2 := mul_le_mul_of_nonneg_right h2 hnn
  rw [abs_le]
  constructor <;> linarith

omit [NeZero n] in
/-- From `T_q W − τ I ⪰ 0` to the blocks. -/
lemma trunc_blocks (b : ℕ) (hb : 0 < b) (W : ℕ → ℕ → ℝ) (hW : ∀ i j, W i j = W j i) (τ : ℝ)
    (hpos : ∀ x, 0 ≤ qform n (fun i j => trunc b W i j - τ * (if i = j then 1 else 0)) x) :
    BlockSum b n (trunc b W) τ :=
  (best_squares_of_band b n (trunc b W) (trunc_symm b W hW) hb (trunc_band b W) τ).mp hpos

/-- **the certificate observation (T15), largest row sum.** `T_q W − τ I ⪰ 0` gives the blocks and `λ_min(W) ≥ τ − r`. -/
theorem certificate_trunc_rowsum (b : ℕ) (hb : 0 < b) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (W : ℕ → ℕ → ℝ) (hAW : ∀ i j : Fin n, A i j = W i j)
    (hW : ∀ i j, W i j = W j i) (τ r : ℝ)
    (hpos : ∀ x, 0 ≤ qform n (fun i j => trunc b W i j - τ * (if i = j then 1 else 0)) x)
    (hr : ∀ i < n, ∑ j ∈ range n, |W i j - trunc b W i j| ≤ r) :
    BlockSum b n (trunc b W) τ ∧ τ - r ≤ lamMin A hA :=
  ⟨trunc_blocks b hb W hW τ hpos,
    certificate_rowsum b A hA W _ hAW τ r (trunc_blocks b hb W hW τ hpos)
      (fun i j => by rw [hW i j, trunc_symm b W hW i j]) hr⟩

/-- **the certificate observation (T15), Frobenius norm.** -/
theorem certificate_trunc_frobenius (b : ℕ) (hb : 0 < b) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (W : ℕ → ℕ → ℝ) (hAW : ∀ i j : Fin n, A i j = W i j)
    (hW : ∀ i j, W i j = W j i) (τ F : ℝ)
    (hpos : ∀ x, 0 ≤ qform n (fun i j => trunc b W i j - τ * (if i = j then 1 else 0)) x)
    (hF : 0 ≤ F) (hr : ∑ i ∈ range n, ∑ j ∈ range n, (W i j - trunc b W i j) ^ 2 ≤ F ^ 2) :
    BlockSum b n (trunc b W) τ ∧ τ - F ≤ lamMin A hA :=
  ⟨trunc_blocks b hb W hW τ hpos,
    certificate_frobenius b A hA W _ hAW τ F (trunc_blocks b hb W hW τ hpos) hF hr⟩

/-- **the certificate observation (T15), spectral norm** (the norm of the measures of `q°`). -/
theorem certificate_trunc_spectral (b : ℕ) (hb : 0 < b) (A : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (W : ℕ → ℕ → ℝ) (hAW : ∀ i j : Fin n, A i j = W i j)
    (hW : ∀ i j, W i j = W j i) (τ r : ℝ)
    (hpos : ∀ x, 0 ≤ qform n (fun i j => trunc b W i j - τ * (if i = j then 1 else 0)) x)
    (AR : Matrix (Fin n) (Fin n) ℝ) (hAR : AR.IsHermitian)
    (hARe : ∀ i j : Fin n, AR i j = W i j - trunc b W i j)
    (h1 : -r ≤ lamMin AR hAR) (h2 : -r ≤ lamMin (-AR) hAR.neg) :
    BlockSum b n (trunc b W) τ ∧ τ - r ≤ lamMin A hA := by
  have hbk := trunc_blocks b hb W hW τ hpos
  exact ⟨hbk, le_lamMin A hA W hAW _ (weyl_bound n W (trunc b W) τ r (blocks_low b _ τ hbk)
    (rest_spectral AR hAR _ hARe r h1 h2))⟩

end Certificates

end BandAlign
end Topimatic

