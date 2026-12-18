/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: A15, T1, T12. -/
import Proof.«1_Framework».T01_01_Foundation
import Proof.«7_The_E_cycle».«74_Band_squares».T12_01_SquareDecomposition
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_03_NeutralPhase

/-!
# Proposition 7.4.a and the defect cells

The band and the cells: what `T12_01_SquareDecomposition.lean` leaves out.

* `best_tau_eigenvalue`, `article_form_eigen`: `τ* = λ_min`, with Mathlib's eigenvalues.
* `ldlt_explicit`, `ldlt_blocks`: the blocks are the columns of `LDLᵀ`, from the first wheel.
* `schur_any_order`, `schur_bound_false`, `elim_order`: the Schur complements, any order.
* `lastSchurComplement`, `share_le`, `pd_of_pivots`, `pd_any_order`: the pivot lemma (T15).
* `certificate_rowsum`, `certificate_frobenius`: `λ_min(W) ≥ τ − ‖rest‖` (certificate observation, T15).

No `sorry`, no `axiom`, no hypothesis other than the frame of each statement.
-/

noncomputable section
namespace Topimatic
namespace BandSchur
open Finset

/-! ## Elimination on an active set -/

/-- The quadratic form on an active set of wheels. -/
def qf (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ∑ i ∈ G, ∑ j ∈ G, M i j * x i * x j

/-- The matrix applied to a vector, on an active set. -/
def app (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (i : ℕ) : ℝ := ∑ j ∈ G, M i j * z j

lemma qf_eq (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    qf G M x = ∑ i ∈ G, x i * app G M x i := by
  unfold qf app
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

lemma qf_congr (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (h : ∀ i ∈ G, x i = y i) :
    qf G M x = qf G M y := by
  unfold qf
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [h i hi, h j hj]

lemma app_congr (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (x y : ℕ → ℝ) (i : ℕ) (h : ∀ j ∈ G, x j = y j) :
    app G M x i = app G M y i := by
  unfold app
  exact sum_congr rfl fun j hj => by rw [h j hj]

/-- One step of Gaussian elimination: the Schur complement on the pivot `e`. -/
def pivotStep (M : ℕ → ℕ → ℝ) (e : ℕ) : ℕ → ℕ → ℝ :=
  fun r s => M r s - M r e * M e s / M e e

/-- The state after eliminating the wheels of a list, in that order. -/
def elim (M : ℕ → ℕ → ℝ) : List ℕ → ℕ → ℕ → ℝ
  | [] => M
  | e :: l => elim (pivotStep M e) l

/-- Every pivot met along the list is nonzero. -/
def PivotsNe (M : ℕ → ℕ → ℝ) : List ℕ → Prop
  | [] => True
  | e :: l => M e e ≠ 0 ∧ PivotsNe (pivotStep M e) l

/-- `S` is the Schur complement of `M` on `G \ E`, in the order-free sense: whenever `z` solves
the equations of `E`, the matrix `M` acts on `G \ E` as `S`. -/
def IsSchur (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (E : Finset ℕ) (S : ℕ → ℕ → ℝ) : Prop :=
  ∀ z : ℕ → ℝ, (∀ i ∈ E, app G M z i = 0) → ∀ r ∈ G \ E, app G M z r = app (G \ E) S z r

/-- Every vector on `G \ E` extends to a solution of the equations of `E`. -/
def Solvable (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (E : Finset ℕ) : Prop :=
  ∀ y : ℕ → ℝ, ∃ z : ℕ → ℝ, (∀ r ∈ G \ E, z r = y r) ∧ ∀ i ∈ E, app G M z i = 0

lemma app_split (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (e r : ℕ) (he : e ∈ G) :
    app G M z r = M r e * z e + app (G.erase e) M z r := by
  unfold app
  rw [add_sum_erase G (fun j => M r j * z j) he]

lemma app_pivot (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (z : ℕ → ℝ) (e r : ℕ) :
    app G (pivotStep M e) z r = app G M z r - M r e / M e e * app G M z e := by
  unfold app pivotStep
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- One pivot: the equation of `e` turns `M` into `pivotStep M e` on the other wheels. -/
lemma step_app (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (e : ℕ) (he : e ∈ G) (hp : M e e ≠ 0) (z : ℕ → ℝ)
    (hz : app G M z e = 0) (r : ℕ) : app G M z r = app (G.erase e) (pivotStep M e) z r := by
  have h := app_split G M z e e he
  rw [hz] at h
  have hze : z e = - app (G.erase e) M z e / M e e := by field_simp; linarith
  rw [app_split G M z e r he, app_pivot, hze]
  field_simp
  ring

/-- The value at the pivot that solves its equation. -/
lemma step_solve (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (e : ℕ) (he : e ∈ G) (hp : M e e ≠ 0) (y : ℕ → ℝ) :
    ∃ z, (∀ r ∈ G.erase e, z r = y r) ∧ app G M z e = 0 := by
  refine ⟨Function.update y e (- app (G.erase e) M y e / M e e), fun r hr => ?_, ?_⟩
  · exact Function.update_of_ne (ne_of_mem_erase hr) _ _
  · have hc : app (G.erase e) M (Function.update y e (- app (G.erase e) M y e / M e e)) e
        = app (G.erase e) M y e :=
      app_congr _ _ _ _ _ fun j hj => Function.update_of_ne (ne_of_mem_erase hj) _ _
    rw [app_split G _ _ e e he, Function.update_self, hc]
    field_simp
    ring

/-- A list of pivots gives the order-free Schur complement, and it is solvable. -/
theorem elim_schur (l : List ℕ) : ∀ (G : Finset ℕ) (M : ℕ → ℕ → ℝ), l.Nodup → (∀ e ∈ l, e ∈ G) →
    PivotsNe M l → IsSchur G M l.toFinset (elim M l) ∧ Solvable G M l.toFinset := by
  induction l with
  | nil =>
    intro G M _ _ _
    refine ⟨fun z _ r _ => ?_, fun y => ⟨y, fun _ _ => rfl, by simp⟩⟩
    simp [elim]
  | cons e l ih =>
    intro G M hnd hl hp
    have he : e ∈ G := hl e (by simp)
    have heN : e ∉ l := (List.nodup_cons.mp hnd).1
    have hlG : ∀ a ∈ l, a ∈ G.erase e := fun a ha =>
      mem_erase.mpr ⟨fun h => heN (h ▸ ha), hl a (by simp [ha])⟩
    obtain ⟨hS, hV⟩ := ih (G.erase e) (pivotStep M e) (List.nodup_cons.mp hnd).2 hlG hp.2
    have hset : G \ (e :: l).toFinset = G.erase e \ l.toFinset := by
      ext a; simp only [mem_sdiff, mem_erase, List.toFinset_cons, mem_insert, List.mem_toFinset]
      tauto
    constructor
    · intro z hz r hr
      have hze : app G M z e = 0 := hz e (by simp)
      rw [hset] at hr ⊢
      rw [step_app G M e he hp.1 z hze r]
      refine hS z (fun i hi => ?_) r hr
      rw [← step_app G M e he hp.1 z hze i]
      exact hz i (by simp at hi ⊢; exact Or.inr hi)
    · intro y
      obtain ⟨z', hz', hE'⟩ := hV y
      obtain ⟨z, hz, hze⟩ := step_solve G M e he hp.1 z'
      refine ⟨z, fun r hr => ?_, fun i hi => ?_⟩
      · rw [hset] at hr
        rw [hz r (mem_sdiff.mp hr).1, hz' r hr]
      · rcases mem_insert.mp (by simpa using hi : i ∈ insert e l.toFinset) with rfl | hi
        · exact hze
        · rw [step_app G M e he hp.1 z hze i,
            app_congr _ _ z z' i hz]
          exact hE' i hi

/-- The Schur complement of a solvable system is unique. -/
theorem schur_unique (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (E : Finset ℕ) (S S' : ℕ → ℕ → ℝ)
    (h : IsSchur G M E S) (h' : IsSchur G M E S') (hV : Solvable G M E) :
    ∀ r ∈ G \ E, ∀ s ∈ G \ E, S r s = S' r s := by
  intro r hr s hs
  obtain ⟨z, hz, hE⟩ := hV fun a => if a = s then 1 else 0
  have key : ∀ T : ℕ → ℕ → ℝ, app (G \ E) T z r = T r s := by
    intro T
    unfold app
    rw [sum_eq_single s]
    · rw [hz s hs]; simp
    · intro b hb hbs; rw [hz b hb]; simp [hbs]
    · intro hn; exact absurd hs hn
  rw [← key S, ← key S', ← h z hE r hr, ← h' z hE r hr]

/-- **The final complement does not depend on the order** (Crabtree–Haynsworth), for two orders with
nonzero pivots. -/
theorem elim_order (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (l₁ l₂ : List ℕ) (h₁ : l₁.Nodup) (h₂ : l₂.Nodup)
    (hs₁ : ∀ e ∈ l₁, e ∈ G) (hs₂ : ∀ e ∈ l₂, e ∈ G) (hset : l₁.toFinset = l₂.toFinset)
    (hp₁ : PivotsNe M l₁) (hp₂ : PivotsNe M l₂) :
    ∀ r ∈ G \ l₁.toFinset, ∀ s ∈ G \ l₁.toFinset, elim M l₁ r s = elim M l₂ r s := by
  obtain ⟨hS₁, hV₁⟩ := elim_schur l₁ G M h₁ hs₁ hp₁
  obtain ⟨hS₂, -⟩ := elim_schur l₂ G M h₂ hs₂ hp₂
  rw [← hset] at hS₂
  exact schur_unique G M _ _ _ hS₁ hS₂ hV₁

/-- The form of a solution equals the form of the complement. -/
lemma qf_schur (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (E : Finset ℕ) (S : ℕ → ℕ → ℝ) (hE : E ⊆ G)
    (h : IsSchur G M E S) (z : ℕ → ℝ) (hz : ∀ i ∈ E, app G M z i = 0) :
    qf G M z = qf (G \ E) S z := by
  rw [qf_eq, qf_eq, ← sum_sdiff hE, sum_eq_zero (s := E) (fun i hi => by rw [hz i hi, mul_zero]),
    add_zero]
  exact sum_congr rfl fun r hr => by rw [h z hz r hr]

/-- **The Schur bound.** If `μ ≥ 0` minorises the Rayleigh quotient on `G`, it minorises it for
every Schur complement. The hypothesis `0 ≤ μ` cannot be dropped: `schur_bound_false`. -/
theorem schur_bound (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (E : Finset ℕ) (S : ℕ → ℕ → ℝ) (hE : E ⊆ G)
    (h : IsSchur G M E S) (hV : Solvable G M E) (μ : ℝ) (hμ : 0 ≤ μ)
    (hlow : ∀ x, μ * ∑ i ∈ G, x i ^ 2 ≤ qf G M x) (y : ℕ → ℝ) :
    μ * ∑ i ∈ G \ E, y i ^ 2 ≤ qf (G \ E) S y := by
  obtain ⟨z, hz, hzE⟩ := hV y
  rw [← qf_congr _ S z y hz, ← qf_schur G M E S hE h z hzE]
  have h1 : ∑ i ∈ G \ E, y i ^ 2 = ∑ i ∈ G \ E, z i ^ 2 :=
    sum_congr rfl fun i hi => by rw [hz i hi]
  have h2 : ∑ i ∈ G \ E, z i ^ 2 ≤ ∑ i ∈ G, z i ^ 2 :=
    sum_le_sum_of_subset_of_nonneg sdiff_subset fun _ _ _ => sq_nonneg _
  rw [h1]
  exact le_trans (mul_le_mul_of_nonneg_left h2 hμ) (hlow z)

lemma qf_single (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (e : ℕ) (he : e ∈ G) :
    qf G M (fun a => if a = e then 1 else 0) = M e e := by
  unfold qf
  rw [sum_eq_single e, sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · intro hn; exact absurd he hn
  · intro b _ hb; simp [hb]
  · intro hn; exact absurd he hn

lemma sum_single (G : Finset ℕ) (e : ℕ) (he : e ∈ G) :
    ∑ i ∈ G, ((fun a => if a = e then (1 : ℝ) else 0) i) ^ 2 = 1 := by
  rw [sum_eq_single e]
  · simp
  · intro b _ hb; simp [hb]
  · intro hn; exact absurd he hn

lemma sdiff_single (G : Finset ℕ) (e : ℕ) : G \ ([e] : List ℕ).toFinset = G.erase e := by
  ext a; simp [mem_sdiff, mem_erase]; tauto

/-- **Any order works on a positive definite form.** All pivots are `≥ μ > 0`, whatever the order,
and every complement met keeps the bound. -/
theorem pd_any_order (l : List ℕ) : ∀ (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (μ : ℝ), 0 < μ → l.Nodup →
    (∀ e ∈ l, e ∈ G) → (∀ x, μ * ∑ i ∈ G, x i ^ 2 ≤ qf G M x) → PivotsNe M l := by
  induction l with
  | nil => intro _ _ _ _ _ _ _; trivial
  | cons e l ih =>
    intro G M μ hμ hnd hl hlow
    have he : e ∈ G := hl e (by simp)
    have hee : μ ≤ M e e := by
      have := hlow (fun a => if a = e then 1 else 0)
      rwa [sum_single G e he, mul_one, qf_single G M e he] at this
    have hp : M e e ≠ 0 := (lt_of_lt_of_le hμ hee).ne'
    refine ⟨hp, ?_⟩
    have heN : e ∉ l := (List.nodup_cons.mp hnd).1
    have hS := elim_schur [e] G M (by simp) (by simpa using he) ⟨hp, trivial⟩
    have hset : G \ ([e] : List ℕ).toFinset = G.erase e := by
      ext a; simp [mem_sdiff, mem_erase]; tauto
    have hE : ([e] : List ℕ).toFinset ⊆ G := by simpa using he
    refine ih (G.erase e) (pivotStep M e) μ hμ (List.nodup_cons.mp hnd).2
      (fun a ha => mem_erase.mpr ⟨fun h => heN (h ▸ ha), hl a (by simp [ha])⟩) fun x => ?_
    have := schur_bound G M _ _ hE hS.1 hS.2 μ hμ.le hlow x
    rw [hset] at this
    exact this

/-- **Proposition 7.4.a, Schur part.** On a positive definite form, for any order of elimination:
the pivots are nonzero and every complement keeps the Rayleigh bound `μ`. -/
theorem schur_any_order (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (μ : ℝ) (hμ : 0 < μ) (l : List ℕ)
    (hnd : l.Nodup) (hl : ∀ e ∈ l, e ∈ G) (hlow : ∀ x, μ * ∑ i ∈ G, x i ^ 2 ≤ qf G M x) (y : ℕ → ℝ) :
    μ * ∑ i ∈ G \ l.toFinset, y i ^ 2 ≤ qf (G \ l.toFinset) (elim M l) y := by
  have hp := pd_any_order l G M μ hμ hnd hl hlow
  obtain ⟨hS, hV⟩ := elim_schur l G M hnd hl hp
  exact schur_bound G M _ _ (fun a ha => hl a (List.mem_toFinset.mp ha)) hS hV μ hμ.le hlow y

/-- **The bound is false without `B ≻ 0`.** For `[[ε, 1], [1, 0]]`, some `μ` minorises the Rayleigh
quotient (the proof takes `μ = −(√(ε² + 4) − ε)/2`), and the complement `−1/ε` lies below it. -/
theorem schur_bound_false (ε : ℝ) (hε : 0 < ε) :
    let M : ℕ → ℕ → ℝ := fun i j => if i = 0 ∧ j = 0 then ε
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then 1 else 0
    ∃ μ : ℝ, (∀ x, μ * ∑ i ∈ range 2, x i ^ 2 ≤ qf (range 2) M x) ∧
      pivotStep M 0 1 1 < μ := by
  intro M
  set m := (Real.sqrt (ε ^ 2 + 4) - ε) / 2 with hm
  have hs : Real.sqrt (ε ^ 2 + 4) ^ 2 = ε ^ 2 + 4 := Real.sq_sqrt (by positivity)
  have hs1 : ε < Real.sqrt (ε ^ 2 + 4) := by
    apply Real.lt_sqrt_of_sq_lt; linarith
  have hm0 : 0 < m := by rw [hm]; linarith
  have hmm : m * (m + ε) = 1 := by rw [hm]; nlinarith
  refine ⟨-m, fun x => ?_, ?_⟩
  · have hq : qf (range 2) M x = ε * x 0 ^ 2 + 2 * x 0 * x 1 := by
      simp only [qf, sum_range_succ, sum_range_zero, M]
      norm_num
      ring
    rw [hq]
    simp only [sum_range_succ, sum_range_zero, zero_add]
    have hpos : 0 < m + ε := by linarith
    have hkey : 0 ≤ (m + ε) * (ε * x 0 ^ 2 + 2 * x 0 * x 1 + m * (x 0 ^ 2 + x 1 ^ 2)) := by
      have : (m + ε) * (ε * x 0 ^ 2 + 2 * x 0 * x 1 + m * (x 0 ^ 2 + x 1 ^ 2))
          = ((m + ε) * x 0 + x 1) ^ 2 + (m * (m + ε) - 1) * x 1 ^ 2 := by ring
      rw [this, hmm]; nlinarith [sq_nonneg ((m + ε) * x 0 + x 1)]
    have := nonneg_of_mul_nonneg_right hkey hpos
    linarith
  · have hval : pivotStep M 0 1 1 = -(1 / ε) := by
      simp [pivotStep, M]
    rw [hval]
    have : m * ε < 1 := by nlinarith
    have h1 : m < 1 / ε := by rwa [lt_div_iff₀ hε]
    linarith

/-- **The last Schur complement.** If `w` solves `M w = e_ℓ` on `G`, the last pivot is `1/w_ℓ`, for any order
of the other wheels. -/
theorem lastSchurComplement (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (ℓ : ℕ) (hℓ : ℓ ∈ G) (l : List ℕ)
    (hnd : l.Nodup) (hl : l.toFinset = G.erase ℓ) (hp : PivotsNe M l) (w : ℕ → ℝ)
    (h1 : app G M w ℓ = 1) (h0 : ∀ i ∈ G.erase ℓ, app G M w i = 0) :
    elim M l ℓ ℓ * w ℓ = 1 := by
  have hs : ∀ e ∈ l, e ∈ G := fun e he =>
    (mem_erase.mp (hl ▸ List.mem_toFinset.mpr he)).2
  obtain ⟨hS, -⟩ := elim_schur l G M hnd hs hp
  have hset : G \ l.toFinset = {ℓ} := by
    rw [hl]; ext a; simp only [mem_sdiff, mem_erase, mem_singleton]
    constructor
    · rintro ⟨ha, hn⟩; by_contra hne; exact hn ⟨hne, ha⟩
    · rintro rfl; exact ⟨hℓ, fun h => h.1 rfl⟩
  have := hS w (by rw [hl]; exact h0) ℓ (by rw [hset]; simp)
  rw [hset, h1] at this
  simpa [app] using this.symm

/-- Every pivot met along the list is positive. -/
def PivotsPos (M : ℕ → ℕ → ℝ) : List ℕ → Prop
  | [] => True
  | e :: l => 0 < M e e ∧ PivotsPos (pivotStep M e) l

lemma pivotStep_symm (M : ℕ → ℕ → ℝ) (e : ℕ) (hsym : ∀ i j, M i j = M j i) (i j : ℕ) :
    pivotStep M e i j = pivotStep M e j i := by
  simp only [pivotStep]; rw [hsym i j, hsym i e, hsym e j]; ring

/-- **Each share taken lowers what remains**, when the pivots are positive. -/
theorem share_le (l : List ℕ) : ∀ (M : ℕ → ℕ → ℝ) (ℓ : ℕ), (∀ i j, M i j = M j i) →
    PivotsPos M l → elim M l ℓ ℓ ≤ M ℓ ℓ := by
  induction l with
  | nil => intro _ _ _ _; exact le_rfl
  | cons e l ih =>
    intro M ℓ hsym hp
    refine le_trans (ih (pivotStep M e) ℓ (pivotStep_symm M e hsym) hp.2) ?_
    simp only [pivotStep]
    have : 0 ≤ M ℓ e * M e ℓ / M e e := by
      rw [hsym e ℓ]; exact div_nonneg (mul_self_nonneg _) hp.1.le
    linarith

/-- One pivot splits the form into a square and the form of the complement. -/
lemma qf_pivot (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (e : ℕ) (he : e ∈ G) (hp : M e e ≠ 0)
    (hsym : ∀ i j, M i j = M j i) (x : ℕ → ℝ) :
    qf G M x = (app G M x e) ^ 2 / M e e + qf (G.erase e) (pivotStep M e) x := by
  set G' := G.erase e with hG'
  set a := app G' M x e with ha
  have h1 : qf G M x = x e * app G M x e + ∑ i ∈ G', x i * app G M x i := by
    rw [qf_eq, add_sum_erase G (fun i => x i * app G M x i) he]
  have h2 : ∑ i ∈ G', x i * app G M x i = x e * a + qf G' M x := by
    rw [qf_eq G' M x, ha]
    unfold app
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase G (fun j => M i j * x j) he, hsym i e]
    ring
  have h3 : qf G' (pivotStep M e) x = qf G' M x - a ^ 2 / M e e := by
    rw [qf_eq G' (pivotStep M e) x, qf_eq G' M x]
    have : a ^ 2 / M e e = ∑ i ∈ G', x i * (M i e / M e e * a) := by
      rw [sq, ha]
      unfold app
      rw [mul_div_right_comm]
      rw [sum_div, sum_mul]
      refine sum_congr rfl fun i _ => ?_
      rw [hsym i e]
      ring
    rw [this, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [app_pivot]
    ring
  have h4 : app G M x e = M e e * x e + a := app_split G M x e e he
  rw [h1, h2, h3, h4]
  field_simp
  ring

/-- **pivot lemma (iii), converse (T15).** Positive pivots along an order of all the wheels force a positive
definite form. -/
theorem pd_of_pivots (l : List ℕ) : ∀ (G : Finset ℕ) (M : ℕ → ℕ → ℝ), l.Nodup → l.toFinset = G →
    (∀ i j, M i j = M j i) → PivotsPos M l → ∀ x, (∃ i ∈ G, x i ≠ 0) → 0 < qf G M x := by
  induction l with
  | nil =>
    intro G M _ hG _ _ x ⟨i, hi, _⟩
    simp at hG; rw [← hG] at hi; simp at hi
  | cons e l ih =>
    intro G M hnd hG hsym hp x ⟨i, hi, hx⟩
    have he : e ∈ G := by rw [← hG]; simp
    have heN : e ∉ l := (List.nodup_cons.mp hnd).1
    have hG' : l.toFinset = G.erase e := by
      rw [← hG]; ext a
      simp only [List.mem_toFinset, mem_erase, List.toFinset_cons, mem_insert]
      constructor
      · intro ha; exact ⟨fun h => heN (h ▸ ha), Or.inr ha⟩
      · rintro ⟨hne, h | h⟩
        · exact absurd h hne
        · exact h
    rw [qf_pivot G M e he hp.1.ne' hsym x]
    by_cases hc : ∃ j ∈ G.erase e, x j ≠ 0
    · have := ih (G.erase e) (pivotStep M e) (List.nodup_cons.mp hnd).2 hG'
        (pivotStep_symm M e hsym) hp.2 x hc
      have h0 : 0 ≤ (app G M x e) ^ 2 / M e e := div_nonneg (sq_nonneg _) hp.1.le
      linarith
    · push Not at hc
      have hxe : x e ≠ 0 := by
        by_contra h
        by_cases hie : i = e
        · exact hx (hie ▸ h)
        · exact hx (hc i (mem_erase.mpr ⟨hie, hi⟩))
      have h0 : qf (G.erase e) (pivotStep M e) x = 0 := by
        unfold qf
        refine sum_eq_zero fun a ha => sum_eq_zero fun b _ => ?_
        rw [hc a ha]; ring
      have h1 : app G M x e = M e e * x e := by
        rw [app_split G M x e e he]
        have : app (G.erase e) M x e = 0 := by
          unfold app
          exact sum_eq_zero fun j hj => by rw [hc j hj, mul_zero]
        rw [this, add_zero]
      rw [h0, add_zero, h1]
      have hne : M e e * x e ≠ 0 := mul_ne_zero hp.1.ne' hxe
      exact div_pos (lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))) hp.1

/-! ## `LDLᵀ`, explicitly, from the first wheel -/

/-- The state after the columns `0, …, k − 1`. A zero pivot changes nothing, since `x / 0 = 0`. -/
def ldlState (M : ℕ → ℕ → ℝ) : ℕ → ℕ → ℕ → ℝ
  | 0 => M
  | k + 1 => pivotStep (ldlState M k) k

/-- The rank-one term of column `k`, `d_k ℓ_k ℓ_kᵀ`; it vanishes at a zero pivot. -/
def ldlTerm (M : ℕ → ℕ → ℝ) (k i j : ℕ) : ℝ :=
  ldlState M k i k * ldlState M k k j / ldlState M k k k

lemma ldlState_succ (M : ℕ → ℕ → ℝ) (k i j : ℕ) :
    ldlState M (k + 1) i j = ldlState M k i j - ldlTerm M k i j := rfl

/-- The sum of the terms, plus the state. -/
lemma ldl_identity (M : ℕ → ℕ → ℝ) (k i j : ℕ) :
    M i j = ∑ c ∈ range k, ldlTerm M c i j + ldlState M k i j := by
  induction k with
  | zero => simp [ldlState]
  | succ k ih => rw [sum_range_succ, ldlState_succ, ih]; ring

lemma qf_two (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (i k : ℕ) (_hik : i ≠ k) (hi : i ∈ G) (hk : k ∈ G)
    (t : ℝ) : qf G M (fun a => t * (if a = i then 1 else 0) + (if a = k then 1 else 0))
      = t ^ 2 * M i i + t * M i k + t * M k i + M k k := by
  unfold qf
  simp only [mul_add, add_mul, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', hi, hk,
    if_true, ite_mul, zero_mul]
  ring

/-- In a positive form, a zero pivot forces a zero column. -/
lemma col_zero (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (hsym : ∀ i j, M i j = M j i) (k : ℕ) (hk : k ∈ G)
    (hp : M k k = 0) (hpsd : ∀ x, 0 ≤ qf G M x) (i : ℕ) (hi : i ∈ G) : M i k = 0 := by
  by_cases hin : i = k
  · rw [hin, hp]
  by_contra ha
  set a := M i k with haa
  have hq := hpsd (fun b => (-a / (M i i + 1)) * (if b = i then 1 else 0)
    + (if b = k then 1 else 0))
  rw [qf_two _ _ _ _ hin hi hk, hp, ← hsym i k, ← haa] at hq
  have hii : 0 ≤ M i i := by
    have := hpsd (fun b => if b = i then 1 else 0)
    rwa [qf_single _ _ _ hi] at this
  have hpos : 0 < M i i + 1 := by linarith
  have ha2 : 0 < a ^ 2 := by positivity
  have key : (-a / (M i i + 1)) ^ 2 * M i i + -a / (M i i + 1) * a + -a / (M i i + 1) * a + 0
      = -(a ^ 2 * (M i i + 2)) / (M i i + 1) ^ 2 := by
    field_simp; ring
  rw [key] at hq
  have : 0 < a ^ 2 * (M i i + 2) / (M i i + 1) ^ 2 := by positivity
  linarith [neg_div ((M i i + 1) ^ 2) (a ^ 2 * (M i i + 2))]

/-- Restricting a positive form to the wheels other than `e`. -/
lemma qf_erase_nonneg (G : Finset ℕ) (M : ℕ → ℕ → ℝ) (e : ℕ) (he : e ∈ G)
    (hpsd : ∀ x, 0 ≤ qf G M x) (x : ℕ → ℝ) : 0 ≤ qf (G.erase e) M x := by
  have h := hpsd (Function.update x e 0)
  have hz : ∀ i, Function.update x e 0 i = if i = e then 0 else x i := by
    intro i; by_cases hi : i = e
    · rw [hi]; simp
    · simp [hi]
  have : qf G M (Function.update x e 0) = qf (G.erase e) M x := by
    unfold qf
    rw [← add_sum_erase G _ he]
    have h0 : ∑ j ∈ G, M e j * Function.update x e 0 e * Function.update x e 0 j = 0 :=
      sum_eq_zero fun j _ => by simp
    rw [h0, zero_add]
    refine sum_congr rfl fun i hi => ?_
    rw [← add_sum_erase G _ he]
    have hi' := ne_of_mem_erase hi
    simp only [Function.update_self, mul_zero, zero_add]
    refine sum_congr rfl fun j hj => ?_
    rw [hz i, hz j, if_neg hi', if_neg (ne_of_mem_erase hj)]
  rwa [this] at h

lemma Ico_erase (k n : ℕ) : (Ico k n).erase k = Ico (k + 1) n := by
  ext a; simp only [mem_erase, mem_Ico]; omega

/-- The invariant of `LDLᵀ` on a positive banded form. -/
theorem ldl_invariant (b n : ℕ) (M : ℕ → ℕ → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hband : ∀ i j, i + b ≤ j → M i j = 0) (hpsd : ∀ x, 0 ≤ qf (Ico 0 n) M x) (k : ℕ) (hk : k ≤ n) :
    (∀ i j, ldlState M k i j = ldlState M k j i) ∧
    (∀ x, 0 ≤ qf (Ico k n) (ldlState M k) x) ∧
    (∀ r s, r < k → s < n → ldlState M k r s = 0) ∧
    (∀ r s, r + b ≤ s → ldlState M k r s = 0) := by
  induction k with
  | zero =>
    exact ⟨hsym, hpsd, fun r _ hr => absurd hr (Nat.not_lt_zero r), hband⟩
  | succ k ih =>
    obtain ⟨hS, hP, hZ, hB⟩ := ih (by omega)
    set N := ldlState M k with hN
    have hkn : k < n := by omega
    have hkG : k ∈ Ico k n := mem_Ico.mpr ⟨le_rfl, hkn⟩
    have hnext : ∀ r s, ldlState M (k + 1) r s = N r s - N r k * N k s / N k k := fun _ _ => rfl
    have hcol : N k k = 0 → ∀ s, s < n → N k s = 0 := by
      intro h0 s hs
      by_cases hsk : s < k
      · rw [hS]; exact hZ s k hsk hkn
      · rw [hS]
        exact col_zero (Ico k n) N hS k hkG h0 hP s (mem_Ico.mpr ⟨by omega, hs⟩)
    refine ⟨pivotStep_symm N k hS, ?_, ?_, ?_⟩
    · intro x
      rw [← Ico_erase]
      by_cases hp : N k k = 0
      · have hst : (ldlState M (k + 1)) = N := by
          funext r s; rw [hnext, hp]; simp
        rw [hst]
        exact qf_erase_nonneg _ _ _ hkG hP x
      · have hS1 := elim_schur [k] (Ico k n) N (by simp) (by simpa using hkG) ⟨hp, trivial⟩
        have hset : Ico k n \ ([k] : List ℕ).toFinset = (Ico k n).erase k := sdiff_single _ _
        have := schur_bound (Ico k n) N _ _ (by simpa using hkG) hS1.1 hS1.2 0 le_rfl
          (fun x => by simpa using hP x) x
        rw [hset] at this
        simpa using this
    · intro r s hr hs
      rw [hnext]
      by_cases hrk : r < k
      · rw [hZ r s hrk hs, hZ r k hrk hkn]; simp
      · have hrk' : r = k := by omega
        subst hrk'
        by_cases hp : N r r = 0
        · rw [hcol hp s hs]; simp
        · field_simp; ring
    · intro r s hrs
      rw [hnext, hB r s hrs]
      by_cases hks : k + b ≤ s
      · rw [hB k s hks]; simp
      · have hrk : r < k := by omega
        rw [hZ r k hrk hkn]; simp

/-- **Proposition 7.4.a, the blocks are `LDLᵀ`.** On a positive form carried by `|i − j| < b`, the
terms of the columns `0, …, n − 1` sum to the form; each is carried by `{k, …, k + b − 1}`, with a
nonnegative pivot; a zero pivot gives a zero term. -/
theorem ldlt_explicit (b n : ℕ) (M : ℕ → ℕ → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hband : ∀ i j, i + b ≤ j → M i j = 0) (hpsd : ∀ x, 0 ≤ qf (Ico 0 n) M x) :
    (∀ i < n, ∀ j < n, M i j = ∑ k ∈ range n, ldlTerm M k i j) ∧
    (∀ k < n, 0 ≤ ldlState M k k k) ∧
    (∀ k < n, ldlState M k k k = 0 → ∀ i j, i < n → j < n → ldlTerm M k i j = 0) ∧
    (∀ k < n, ∀ i j, i < n → j < n → ldlTerm M k i j ≠ 0 →
      k ≤ i ∧ i < k + b ∧ k ≤ j ∧ j < k + b) := by
  have hinv := ldl_invariant b n M hsym hband hpsd
  refine ⟨fun i hi j hj => ?_, fun k hk => ?_, fun k hk h0 i j _ _ => ?_, fun k hk i j hi hj h => ?_⟩
  · have := ldl_identity M n i j
    rwa [(hinv n le_rfl).2.2.1 i j hi hj, add_zero] at this
  · obtain ⟨-, hP, -, -⟩ := hinv k hk.le
    have := hP (fun a => if a = k then 1 else 0)
    rwa [qf_single _ _ _ (mem_Ico.mpr ⟨le_rfl, hk⟩)] at this
  · simp [ldlTerm, h0]
  · obtain ⟨hS, -, hZ, hB⟩ := hinv k hk.le
    have hi1 : ldlState M k i k ≠ 0 := fun h0 => h (by simp [ldlTerm, h0])
    have hj1 : ldlState M k k j ≠ 0 := fun h0 => h (by simp [ldlTerm, h0])
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hc; exact hi1 (hZ i k (by omega) hk)
    · by_contra hc; exact hi1 (by rw [hS]; exact hB k i (by omega))
    · by_contra hc; exact hj1 (by rw [hS]; exact hZ j k (by omega) hk)
    · by_contra hc; exact hj1 (hB k j (by omega))

/-! ## The defect cells -/








/-! ## The rest and Weyl's bound -/

lemma qform_sub (n : ℕ) (W T : ℕ → ℕ → ℝ) (x : ℕ → ℝ) :
    qform n W x = qform n T x + qform n (fun i j => W i j - T i j) x := by
  unfold qform
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  exact sum_congr rfl fun j _ => by ring

/-- **Weyl's bound, form of the certificate observation (T15).** If `T − τ` is positive and the rest is bounded by `r`,
then `τ − r` minorises the Rayleigh quotient of `W`. -/
theorem weyl_bound (n : ℕ) (W T : ℕ → ℕ → ℝ) (τ r : ℝ)
    (hT : ∀ x, τ * ∑ i ∈ range n, x i ^ 2 ≤ qform n T x)
    (hR : ∀ x, |qform n (fun i j => W i j - T i j) x| ≤ r * ∑ i ∈ range n, x i ^ 2) (x : ℕ → ℝ) :
    (τ - r) * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x := by
  rw [qform_sub n W T x]
  have h1 := hT x
  have h2 := neg_abs_le (qform n (fun i j => W i j - T i j) x)
  have h3 := hR x
  linarith

/-- The rest, bounded by its largest row sum (the norm of the certificate observation). -/
theorem rest_rowsum (n : ℕ) (R : ℕ → ℕ → ℝ) (hsym : ∀ i j, R i j = R j i) (r : ℝ)
    (hr : ∀ i < n, ∑ j ∈ range n, |R i j| ≤ r) (x : ℕ → ℝ) :
    |qform n R x| ≤ r * ∑ i ∈ range n, x i ^ 2 := by
  have hterm : ∀ i j, |R i j * x i * x j| ≤ |R i j| * ((x i ^ 2 + x j ^ 2) / 2) := by
    intro i j
    rw [abs_mul, abs_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    rw [← abs_mul]
    exact abs_le.mpr ⟨by nlinarith [sq_nonneg (x i + x j)], by nlinarith [sq_nonneg (x i - x j)]⟩
  have hhalf : ∑ i ∈ range n, ∑ j ∈ range n, |R i j| * x i ^ 2
      ≤ r * ∑ i ∈ range n, x i ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hr i (mem_range.mp hi)) (sq_nonneg _)
  have hswap : ∑ i ∈ range n, ∑ j ∈ range n, |R i j| * x j ^ 2
      = ∑ i ∈ range n, ∑ j ∈ range n, |R i j| * x i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsym j i]
  calc |qform n R x| ≤ ∑ i ∈ range n, ∑ j ∈ range n, |R i j * x i * x j| := by
        unfold qform
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun i _ => abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, |R i j| * ((x i ^ 2 + x j ^ 2) / 2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ = (∑ i ∈ range n, ∑ j ∈ range n, |R i j| * x i ^ 2) / 2
        + (∑ i ∈ range n, ∑ j ∈ range n, |R i j| * x j ^ 2) / 2 := by
        rw [sum_div, sum_div, ← sum_add_distrib]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_div, sum_div, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by ring
    _ ≤ r * ∑ i ∈ range n, x i ^ 2 := by rw [hswap]; linarith

/-- The rest, bounded by its Frobenius norm (the norm used by the certificate computed outside Lean). -/
theorem rest_frobenius (n : ℕ) (R : ℕ → ℕ → ℝ) (F : ℝ) (hF : 0 ≤ F)
    (hr : ∑ i ∈ range n, ∑ j ∈ range n, R i j ^ 2 ≤ F ^ 2) (x : ℕ → ℝ) :
    |qform n R x| ≤ F * ∑ i ∈ range n, x i ^ 2 := by
  set G := range n ×ˢ range n
  have h1 : qform n R x = ∑ p ∈ G, R p.1 p.2 * (x p.1 * x p.2) := by
    unfold qform
    rw [sum_product]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h2 : ∑ p ∈ G, R p.1 p.2 ^ 2 = ∑ i ∈ range n, ∑ j ∈ range n, R i j ^ 2 := by
    rw [sum_product]
  have h3 : ∑ p ∈ G, (x p.1 * x p.2) ^ 2 = (∑ i ∈ range n, x i ^ 2) ^ 2 := by
    rw [sum_product, sq (∑ i ∈ range n, x i ^ 2), sum_mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have hcs := sum_mul_sq_le_sq_mul_sq G (fun p => R p.1 p.2) (fun p => x p.1 * x p.2)
  rw [← h1, h2, h3] at hcs
  have hnn : 0 ≤ ∑ i ∈ range n, x i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have : qform n R x ^ 2 ≤ (F * ∑ i ∈ range n, x i ^ 2) ^ 2 := by
    rw [mul_pow]
    exact le_trans hcs (mul_le_mul_of_nonneg_right hr (sq_nonneg _))
  exact abs_le_of_sq_le_sq this (by positivity)

/-! ## Rayleigh and the eigenvalues of Mathlib -/

section Eigen
open Matrix
variable {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
include hA

instance : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩⟩

/-- The smallest eigenvalue, in Mathlib's sense. -/
def lamMin : ℝ := ⨅ i, hA.eigenvalues i

omit [NeZero n] in
lemma lamMin_le (i : Fin n) : lamMin A hA ≤ hA.eigenvalues i :=
  ciInf_le (Set.finite_range _).bddBelow i

lemma exists_lamMin : ∃ i, hA.eigenvalues i = lamMin A hA := exists_eq_ciInf_of_finite

omit [NeZero n] in
/-- Rayleigh's lower bound. -/
theorem rayleigh_lower (x : Fin n → ℝ) : lamMin A hA * (x ⬝ᵥ x) ≤ x ⬝ᵥ A *ᵥ x := by
  have hpsd : (A - lamMin A hA • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    have hH : (A - lamMin A hA • (1 : Matrix (Fin n) (Fin n) ℝ)).IsHermitian := by
      apply IsHermitian.sub hA
      simp [IsHermitian]
    set U := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ) with hU
    have hUU : U * star U = 1 := Unitary.coe_mul_star_self hA.eigenvectorUnitary
    have hdec : A - lamMin A hA • (1 : Matrix (Fin n) (Fin n) ℝ)
        = U * diagonal (fun i => hA.eigenvalues i - lamMin A hA) * Uᴴ := by
      have hsp : A = U * diagonal hA.eigenvalues * Uᴴ := by
        conv_lhs => rw [hA.spectral_theorem]
        simp [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, hU]
      have hd : diagonal (fun i => hA.eigenvalues i - lamMin A hA)
          = diagonal hA.eigenvalues - lamMin A hA • (1 : Matrix (Fin n) (Fin n) ℝ) := by
        ext i j
        by_cases h : i = j <;> simp [h]
      rw [hd, mul_sub, sub_mul, ← hsp, Matrix.mul_smul, Matrix.smul_mul, mul_one,
        ← star_eq_conjTranspose, hUU]
    rw [hdec]
    apply PosSemidef.mul_mul_conjTranspose_same
    rw [posSemidef_diagonal_iff]
    intro i
    simpa using lamMin_le A hA i
  have := hpsd.dotProduct_mulVec_nonneg x
  simp only [star_trivial, sub_mulVec, smul_mulVec, one_mulVec, dotProduct_sub,
    dotProduct_smul, smul_eq_mul] at this
  linarith

/-- The bound is attained, at an eigenvector of norm one. -/
theorem rayleigh_attained : ∃ v : Fin n → ℝ, v ⬝ᵥ v = 1 ∧ v ⬝ᵥ A *ᵥ v = lamMin A hA := by
  obtain ⟨i, hi⟩ := exists_lamMin A hA
  refine ⟨⇑(hA.eigenvectorBasis i), ?_, ?_⟩
  · have h := hA.eigenvectorBasis.orthonormal.1 i
    have h2 := EuclideanSpace.inner_eq_star_dotProduct (hA.eigenvectorBasis i)
      (hA.eigenvectorBasis i)
    have h3 : inner ℝ (hA.eigenvectorBasis i) (hA.eigenvectorBasis i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, h]; norm_num
    have h4 := h2.symm.trans h3
    simpa using h4
  · have h := hA.eigenvalues_eq i
    simp only [RCLike.re_to_real, star_trivial] at h
    rw [← h, hi]

end Eigen

/-! ## Bridges to `T12_01_SquareDecomposition.lean` -/

section Bridge
open Matrix

lemma qform_eq_qf (n : ℕ) (M : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : qform n M x = qf (Ico 0 n) M x := by
  rw [Nat.Ico_zero_eq_range]; rfl

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
lemma dot_self (x : ℕ → ℝ) :
    (fun i : Fin n => x i) ⬝ᵥ (fun i : Fin n => x i) = ∑ i ∈ range n, x i ^ 2 := by
  rw [sum_range]
  simp [dotProduct, sq]

omit [NeZero n] in
lemma dot_form (A : Matrix (Fin n) (Fin n) ℝ) (B : ℕ → ℕ → ℝ) (hAB : ∀ i j : Fin n, A i j = B i j)
    (x : ℕ → ℝ) : (fun i : Fin n => x i) ⬝ᵥ A *ᵥ (fun i : Fin n => x i) = qform n B x := by
  unfold qform
  rw [sum_range]
  simp only [dotProduct, mulVec, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range]
  refine sum_congr rfl fun j _ => ?_
  rw [hAB]
  ring

omit [NeZero n] in
/-- The Rayleigh lower bound of `T12_01_SquareDecomposition.lean`, for Mathlib's smallest eigenvalue. -/
theorem rayleigh_low (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (B : ℕ → ℕ → ℝ)
    (hAB : ∀ i j : Fin n, A i j = B i j) (x : ℕ → ℝ) :
    lamMin A hA * ∑ i ∈ range n, x i ^ 2 ≤ qform n B x := by
  rw [← dot_self, ← dot_form A B hAB]
  exact rayleigh_lower A hA _

/-- The extension by zero of an eigenvector. -/
theorem rayleigh_att (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (B : ℕ → ℕ → ℝ)
    (hAB : ∀ i j : Fin n, A i j = B i j) :
    ∃ x : ℕ → ℝ, ∑ i ∈ range n, x i ^ 2 = 1 ∧ qform n B x = lamMin A hA := by
  obtain ⟨v, hv1, hv2⟩ := rayleigh_attained A hA
  set x : ℕ → ℝ := fun a => if h : a < n then v ⟨a, h⟩ else 0 with hx
  have hxv : (fun i : Fin n => x i) = v := by
    funext i; simp [hx]
  refine ⟨x, ?_, ?_⟩
  · rw [← dot_self, hxv, hv1]
  · rw [← dot_form A B hAB, hxv, hv2]

/-- **`τ* = λ_min`, with Mathlib's eigenvalues.** -/
theorem best_tau_eigenvalue (b : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (B : ℕ → ℕ → ℝ) (hAB : ∀ i j : Fin n, A i j = B i j) (hsymm : ∀ i j, B i j = B j i)
    (hb : 0 < b) (hband : ∀ i j, i + b ≤ j → B i j = 0) :
    IsGreatest {τ | BlockSum b n B τ} (lamMin A hA) := by
  refine best_tau_of_band b n B hsymm hb hband _ (rayleigh_low A hA B hAB) ?_
  obtain ⟨x, h1, h2⟩ := rayleigh_att A hA B hAB
  exact ⟨x, by rw [h1]; norm_num, by rw [h1, h2, mul_one]⟩

/-- **Proposition 7.4.a, as written.** `n ≥ b ≥ 1`, `B` symmetric, carried by `|i − j| < b`: the
smallest eigenvalue is the greatest `τ` for which `B − τ I` is a sum of symmetric positive blocks on
`b` consecutive wheels among the `n` first. -/
theorem article_form_eigen (b : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (B : ℕ → ℕ → ℝ) (hAB : ∀ i j : Fin n, A i j = B i j) (hsymm : ∀ i j, B i j = B j i)
    (hb : 0 < b) (hn : b ≤ n) (hband : ∀ i j, i + b ≤ j → B i j = 0) :
    IsGreatest {τ : ℝ | ∃ L : List (ℕ × (ℕ → ℕ → ℝ)),
        (∀ p ∈ L, IsBlockB b p.1 p.2 ∧ p.1 + b ≤ n ∧ ∀ i j, p.2 i j = p.2 j i) ∧
        ∀ i < n, ∀ j < n, B i j - τ * (if i = j then 1 else 0) = (L.map fun p => p.2 i j).sum}
      (lamMin A hA) := by
  constructor
  · obtain ⟨L, -, hL, hLk, hLr, -, hLM⟩ :=
      squares_of_band b n (fun i j => B i j - lamMin A hA * (if i = j then 1 else 0))
        (fun i j => by dsimp only; rw [hsymm i j]; by_cases hij : i = j <;> simp [hij, eq_comm])
        (fun i j hij => by dsimp only; rw [hband i j hij, if_neg (by omega)]; ring)
        (fun x => by rw [qform_shift]; linarith [rayleigh_low A hA B hAB x])
    refine ⟨L, fun p hp => ⟨hL p hp, ?_, ?_⟩, hLM⟩
    · have := hLk p hp; omega
    · obtain ⟨c, d, -, h⟩ := hLr p hp
      intro i j; rw [h i j, h j i]; ring
  · rintro τ ⟨L, hL, hLM⟩
    exact (best_tau_eigenvalue b A hA B hAB hsymm hb hband).2
      ⟨L, fun p hp => (hL p hp).1, hLM⟩

/-- A Rayleigh lower bound lies below the smallest eigenvalue. -/
theorem le_lamMin (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian) (W : ℕ → ℕ → ℝ)
    (hAW : ∀ i j : Fin n, A i j = W i j) (μ : ℝ)
    (h : ∀ x, μ * ∑ i ∈ range n, x i ^ 2 ≤ qform n W x) : μ ≤ lamMin A hA := by
  obtain ⟨x, h1, h2⟩ := rayleigh_att A hA W hAW
  have := h x
  rwa [h1, mul_one, h2] at this

omit [NeZero n] in
/-- `T − τ I`, a sum of blocks, minorises `T` by `τ`. -/
lemma blocks_low (b : ℕ) (T : ℕ → ℕ → ℝ) (τ : ℝ) (hT : BlockSum b n T τ) (x : ℕ → ℝ) :
    τ * ∑ i ∈ range n, x i ^ 2 ≤ qform n T x := by
  obtain ⟨L, hL, hLM⟩ := hT
  have := qform_nonneg_of_blocks b n _ L hL hLM x
  rw [qform_shift] at this
  linarith

/-- **Certificate observation, the certificate, with the largest row sum.** If `T − τ I` is a sum of blocks on
`b` consecutive wheels and `r` bounds the row sums of the rest, then `λ_min(W) ≥ τ − r`. -/
theorem certificate_rowsum (b : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (W T : ℕ → ℕ → ℝ) (hAW : ∀ i j : Fin n, A i j = W i j) (τ r : ℝ) (hT : BlockSum b n T τ)
    (hsymR : ∀ i j, W i j - T i j = W j i - T j i)
    (hr : ∀ i < n, ∑ j ∈ range n, |W i j - T i j| ≤ r) : τ - r ≤ lamMin A hA :=
  le_lamMin A hA W hAW _ (weyl_bound n W T τ r (blocks_low b T τ hT)
    (rest_rowsum n _ hsymR r hr))

/-- **Certificate observation, the certificate, with the Frobenius norm.** -/
theorem certificate_frobenius (b : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsHermitian)
    (W T : ℕ → ℕ → ℝ) (hAW : ∀ i j : Fin n, A i j = W i j) (τ F : ℝ) (hT : BlockSum b n T τ)
    (hF : 0 ≤ F) (hr : ∑ i ∈ range n, ∑ j ∈ range n, (W i j - T i j) ^ 2 ≤ F ^ 2) :
    τ - F ≤ lamMin A hA :=
  le_lamMin A hA W hAW _ (weyl_bound n W T τ F (blocks_low b T τ hT)
    (rest_frobenius n _ F hF hr))

end Bridge

/-- **The terms of `LDLᵀ` are the blocks.** On a positive form on the first `n` wheels, carried by
`|i − j| < b`, each column, cut to the `n` wheels, is a positive block on `{k, …, k + b − 1}`, and
the columns sum to the form. -/
theorem ldlt_blocks (b n : ℕ) (M : ℕ → ℕ → ℝ) (hsym : ∀ i j, M i j = M j i)
    (hband : ∀ i j, i + b ≤ j → M i j = 0) (hpsd : ∀ x, 0 ≤ qform n M x) :
    (∀ k < n, IsBlockB b k fun i j => if i < n ∧ j < n then ldlTerm M k i j else 0) ∧
    (∀ i < n, ∀ j < n, M i j = ∑ k ∈ range n, if i < n ∧ j < n then ldlTerm M k i j else 0) := by
  have hpsd' : ∀ x, 0 ≤ qf (Ico 0 n) M x := fun x => by rw [← qform_eq_qf]; exact hpsd x
  obtain ⟨hsum, hpiv, -, hsupp⟩ := ldlt_explicit b n M hsym hband hpsd'
  constructor
  · intro k hk
    refine ⟨fun i j h => ?_, fun N x => ?_⟩
    · dsimp only at h
      by_cases hij : i < n ∧ j < n
      · rw [if_pos hij] at h
        exact hsupp k hk i j hij.1 hij.2 h
      · rw [if_neg hij] at h; exact absurd rfl h
    · obtain ⟨hS, -, -, -⟩ := ldl_invariant b n M hsym hband hpsd' k hk.le
      set p := ldlState M k k k with hp
      set c : ℕ → ℝ := fun a => if a < n then ldlState M k a k else 0 with hc
      have hC : ∀ i j, (if i < n ∧ j < n then ldlTerm M k i j else 0) = c i * c j / p := by
        intro i j
        simp only [hc, ldlTerm, ← hp]
        by_cases hi : i < n
        · by_cases hj : j < n
          · simp [hi, hj, hS k j]
          · simp [hj]
        · simp [hi]
      have : qform N (fun i j => if i < n ∧ j < n then ldlTerm M k i j else 0) x
          = (∑ i ∈ range N, c i * x i) ^ 2 / p := by
        unfold qform
        rw [sq, sum_mul_sum, sum_div]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_div]
        refine sum_congr rfl fun j _ => ?_
        dsimp only
        rw [hC]; ring
      rw [this]
      exact div_nonneg (sq_nonneg _) (hpiv k hk)
  · intro i hi j hj
    rw [hsum i hi j hj]
    exact sum_congr rfl fun k _ => by rw [if_pos ⟨hi, hj⟩]


end BandSchur
end Topimatic

