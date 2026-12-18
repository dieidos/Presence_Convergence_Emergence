/- Principal attachment: T12; location: Proof.
Used by the 33 anchors: T1, T12. -/
import Proof.«1_Framework».T01_01_Foundation

/-!
# The best squares on a band of width `b` (generalisation of Proposition 7.4.a)

The best squares of three terms, with `3` replaced by a
free width `b`. The proof is the same elimination of the last term; `b` is never constrained.

Added with respect to the file at three terms:
* each block has rank one, `C i j = c i * c j / p` with `0 < p`;
* there are at most `n` blocks (one per column of `L`; a zero pivot gives none);
* each block index satisfies `k = 0 ∨ k + b ≤ n`, so that for `b ≤ n` the blocks regroup on the
  `n - b + 1` windows of `b` consecutive terms;
* `best_tau_of_band`: the set of admissible `τ` has greatest element the Rayleigh minimum.
-/

noncomputable section

namespace Topimatic

/-- A block on `b` consecutive terms `k, …, k + b - 1`, positive semidefinite. -/
def IsBlockB (b k : ℕ) (C : ℕ → ℕ → ℝ) : Prop :=
  (∀ i j, C i j ≠ 0 → k ≤ i ∧ i < k + b ∧ k ≤ j ∧ j < k + b) ∧ ∀ N x, 0 ≤ qform N C x


/-- **Squares on a band, decomposition.** A symmetric form carried by `|i − j| < b` that is
positive semidefinite on the first `n` terms is, on those terms, a sum of at most `n` rank-one
positive semidefinite blocks on `b` consecutive terms, each supported in the first `n` terms. -/
theorem squares_of_band (b n : ℕ) (M : ℕ → ℕ → ℝ) (hsymm : ∀ i j, M i j = M j i)
    (hband : ∀ i j, i + b ≤ j → M i j = 0) (hpsd : ∀ x, 0 ≤ qform n M x) :
    ∃ L : List (ℕ × (ℕ → ℕ → ℝ)), L.length ≤ n ∧ (∀ p ∈ L, IsBlockB b p.1 p.2) ∧
      (∀ p ∈ L, p.1 = 0 ∨ p.1 + b ≤ n) ∧
      (∀ p ∈ L, ∃ (c : ℕ → ℝ) (d : ℝ), 0 < d ∧ ∀ i j, p.2 i j = c i * c j / d) ∧
      (∀ p ∈ L, ∀ i j, p.2 i j ≠ 0 → i < n ∧ j < n) ∧
      ∀ i < n, ∀ j < n, M i j = (L.map fun p => p.2 i j).sum := by
  induction n generalizing M with
  | zero =>
    exact ⟨[], by simp, by simp, by simp, by simp, by simp,
      fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ n ih =>
    have hp0 : 0 ≤ M n n := by
      have := hpsd (fun a => if a = n then 1 else 0)
      rwa [qform_one _ _ _ (Nat.lt_succ_self n)] at this
    -- the restriction of a form to the first `n` terms
    have hres : ∀ (M' : ℕ → ℕ → ℝ), (∀ x, 0 ≤ qform (n + 1) M' x) → ∀ x, 0 ≤ qform n M' x := by
      intro M' h x
      have := h (fun a => if a < n then x a else 0)
      rw [qform_succ] at this
      have e1 : qform n M' (fun a => if a < n then x a else 0) = qform n M' x := by
        unfold qform
        refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hi hj
        simp [hi, hj]
      simp only [lt_irrefl, if_false, mul_zero, add_zero] at this
      rwa [e1] at this
    rcases eq_or_lt_of_le hp0 with hp | hp
    · -- `M n n = 0`: the last column vanishes
      have hcol : ∀ i < n + 1, M i n = 0 := by
        intro i hi
        by_cases hin : i = n
        · rw [hin, ← hp]
        by_contra ha
        have hi' : i < n + 1 := hi
        set a := M i n
        have hq := hpsd (fun b => (-a / (M i i + 1)) * (if b = i then 1 else 0)
          + (if b = n then 1 else 0))
        rw [qform_two _ _ _ _ hin hi' (Nat.lt_succ_self n), ← hp, ← hsymm i n] at hq
        have hii : 0 ≤ M i i := by
          have := hpsd (fun b => if b = i then 1 else 0)
          rwa [qform_one _ _ _ hi'] at this
        have hpos : 0 < M i i + 1 := by linarith
        have ha2 : 0 < a ^ 2 := by positivity
        have key : (-a / (M i i + 1)) ^ 2 * M i i + -a / (M i i + 1) * a + -a / (M i i + 1) * a
            = -(a ^ 2 * (M i i + 2)) / (M i i + 1) ^ 2 := by
          field_simp; ring
        rw [key] at hq
        have : 0 < a ^ 2 * (M i i + 2) / (M i i + 1) ^ 2 := by positivity
        linarith [neg_div ((M i i + 1) ^ 2) (a ^ 2 * (M i i + 2))]
      obtain ⟨L, hLl, hL, hLk, hLr, hLs, hLM⟩ := ih M hsymm hband (hres M hpsd)
      refine ⟨L, by omega, hL, fun p hp => ?_, hLr, fun p hp i j h => ?_, fun i hi j hj => ?_⟩
      · have := hLk p hp; omega
      · have := hLs p hp i j h; omega
      · have hsum0 : ∀ i j, (i = n ∨ j = n) → (L.map fun p => p.2 i j).sum = 0 := by
          intro i j hij
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
          by_contra h
          have := hLs p hp i j h
          omega
        by_cases hin : i < n
        · by_cases hjn : j < n
          · exact hLM i hin j hjn
          · have hj' : j = n := by omega
            rw [hsum0 i j (Or.inr hj'), hj']
            exact hcol i hi
        · have hi' : i = n := by omega
          rw [hsum0 i j (Or.inl hi'), hi', hsymm]
          exact hcol j hj
    · -- `M n n > 0`: eliminate the last term
      set p := M n n with hpdef
      set c : ℕ → ℝ := fun a => if a ≤ n then M a n else 0 with hc
      set C : ℕ → ℕ → ℝ := fun a b => c a * c b / p with hC
      have hcn : c n = p := by simp [hc, hpdef]
      have hcsupp : ∀ a, c a ≠ 0 → n < a + b ∧ a ≤ n := by
        intro a ha
        simp only [hc] at ha
        split_ifs at ha with h
        · refine ⟨?_, h⟩
          by_contra h'
          exact ha (hband a n (by omega))
        · exact absurd rfl ha
      have hCblock : IsBlockB b (n + 1 - b) C := by
        refine ⟨fun i j h => ?_, fun N x => ?_⟩
        · have hi : c i ≠ 0 := fun h0 => h (by simp [hC, h0])
          have hj : c j ≠ 0 := fun h0 => h (by simp [hC, h0])
          have := hcsupp i hi; have := hcsupp j hj
          omega
        · unfold qform
          have : ∑ i ∈ Finset.range N, ∑ j ∈ Finset.range N, C i j * x i * x j
              = (∑ i ∈ Finset.range N, c i * x i) ^ 2 / p := by
            rw [sq, Finset.sum_mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j _ => by simp only [hC]; ring
          rw [this]; positivity
      set M' : ℕ → ℕ → ℝ := fun a b => M a b - C a b with hM'
      have hM'symm : ∀ i j, M' i j = M' j i := by
        intro i j; simp only [hM', hC]; rw [hsymm]; ring
      have hM'band : ∀ i j, i + b ≤ j → M' i j = 0 := by
        intro i j hij
        simp only [hM', hC]
        rw [hband i j hij]
        by_cases hci : c i = 0
        · simp [hci]
        by_cases hcj : c j = 0
        · simp [hcj]
        have := hcsupp i hci; have := hcsupp j hcj
        omega
      have hM'psd : ∀ x, 0 ≤ qform n M' x := by
        intro x
        set s := ∑ a ∈ Finset.range n, M a n * x a with hs
        set y : ℕ → ℝ := fun a => if a < n then x a else -s / p with hy
        have hq := hpsd y
        rw [qform_succ] at hq
        have hyx : ∀ a ∈ Finset.range n, y a = x a := fun a ha => by
          rw [Finset.mem_range] at ha; simp [hy, ha]
        have hyn : y n = -s / p := by simp [hy]
        have e1 : qform n M y = qform n M x := by
          unfold qform
          refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
          rw [hyx i hi, hyx j hj]
        have e2 : ∑ i ∈ Finset.range n, M i n * y i = s :=
          Finset.sum_congr rfl fun i hi => by rw [hyx i hi]
        have e3 : ∑ j ∈ Finset.range n, M n j * y j = s :=
          Finset.sum_congr rfl fun j hj => by rw [hyx j hj, hsymm]
        rw [e1, e2, e3, hyn] at hq
        have e4 : qform n M' x = qform n M x - s ^ 2 / p := by
          unfold qform
          have hC' : ∀ i ∈ Finset.range n, ∀ j ∈ Finset.range n, C i j = M i n * M j n / p := by
            intro i hi j hj
            rw [Finset.mem_range] at hi hj
            simp [hC, hc, show i ≤ n by omega, show j ≤ n by omega]
          have : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, C i j * x i * x j = s ^ 2 / p := by
            rw [hs, sq, Finset.sum_mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun i hi => ?_
            rw [Finset.sum_div]
            exact Finset.sum_congr rfl fun j hj => by rw [hC' i hi j hj]; ring
          rw [← this, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by simp only [hM']; ring
        rw [e4]
        have : qform n M x + s * (-s / p) + s * (-s / p) + p * (-s / p) * (-s / p)
            = qform n M x - s ^ 2 / p := by field_simp; ring
        linarith
      obtain ⟨L, hLl, hL, hLk, hLr, hLs, hLM⟩ := ih M' hM'symm hM'band hM'psd
      refine ⟨(n + 1 - b, C) :: L, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [List.length_cons]; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact hCblock
        · exact hL q hq
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · dsimp only; omega
        · have := hLk q hq; omega
      · intro q hq
        rcases List.mem_cons.mp hq with rfl | hq
        · exact ⟨c, p, hp, fun i j => rfl⟩
        · exact hLr q hq
      · intro q hq i j h
        rcases List.mem_cons.mp hq with rfl | hq
        · have hi : c i ≠ 0 := fun h0 => h (by simp [hC, h0])
          have hj : c j ≠ 0 := fun h0 => h (by simp [hC, h0])
          have := hcsupp i hi; have := hcsupp j hj
          omega
        · have := hLs q hq i j h; omega
      · intro i hi j hj
        simp only [List.map_cons, List.sum_cons]
        have hsum0 : ∀ i j, (i = n ∨ j = n) → (L.map fun p => p.2 i j).sum = 0 := by
          intro i j hij
          apply List.sum_eq_zero
          intro v hv
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hv
          by_contra h
          have := hLs q hq i j h
          omega
        by_cases hin : i < n
        · by_cases hjn : j < n
          · rw [← hLM i hin j hjn]; simp only [hM']; ring
          · have hj' : j = n := by omega
            rw [hsum0 i j (Or.inr hj'), hj', add_zero]
            simp only [hC, hc, show i ≤ n by omega, le_refl, if_true, ← hpdef]
            field_simp
        · have hi' : i = n := by omega
          rw [hsum0 i j (Or.inl hi'), hi', add_zero]
          simp only [hC, hc, show j ≤ n by omega, le_refl, if_true, ← hpdef]
          rw [hsymm n j]
          field_simp

/-- A sum of positive blocks is positive (the converse direction). -/
lemma qform_nonneg_of_blocks (b n : ℕ) (M : ℕ → ℕ → ℝ) (L : List (ℕ × (ℕ → ℕ → ℝ)))
    (hL : ∀ p ∈ L, IsBlockB b p.1 p.2)
    (hLM : ∀ i < n, ∀ j < n, M i j = (L.map fun p => p.2 i j).sum) (x : ℕ → ℝ) :
    0 ≤ qform n M x := by
  have e : qform n M x = qform n (fun i j => (L.map fun p => p.2 i j).sum) x := by
    unfold qform
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hi hj
    dsimp only
    rw [hLM i hi j hj]
  rw [e, qform_list_sum]
  apply List.sum_nonneg
  intro v hv
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
  exact (hL p hp).2 n x

/-- `B − τ I` is a sum of blocks on `b` consecutive terms. -/
def BlockSum (b n : ℕ) (B : ℕ → ℕ → ℝ) (τ : ℝ) : Prop :=
  ∃ L : List (ℕ × (ℕ → ℕ → ℝ)), (∀ p ∈ L, IsBlockB b p.1 p.2) ∧
    ∀ i < n, ∀ j < n, B i j - τ * (if i = j then 1 else 0) = (L.map fun p => p.2 i j).sum

/-- **The best squares on a band.** For a symmetric form `B` carried by `|i − j| < b` and a real
`τ`, `B − τ I` is positive semidefinite on the first `n` terms iff it is, on those terms, a sum
of positive semidefinite blocks on `b` consecutive terms. -/
theorem best_squares_of_band (b n : ℕ) (B : ℕ → ℕ → ℝ) (hsymm : ∀ i j, B i j = B j i)
    (hb : 0 < b) (hband : ∀ i j, i + b ≤ j → B i j = 0) (τ : ℝ) :
    (∀ x, 0 ≤ qform n (fun i j => B i j - τ * (if i = j then 1 else 0)) x) ↔
      BlockSum b n B τ := by
  constructor
  · intro h
    obtain ⟨L, -, hL, -, -, -, hLM⟩ :=
      squares_of_band b n (fun i j => B i j - τ * (if i = j then 1 else 0))
        (fun i j => by dsimp only; rw [hsymm i j]; by_cases hij : i = j <;> simp [hij, eq_comm])
        (fun i j hij => by dsimp only; rw [hband i j hij, if_neg (by omega)]; ring) h
    exact ⟨L, hL, hLM⟩
  · rintro ⟨L, hL, hLM⟩ x
    exact qform_nonneg_of_blocks b n _ L hL hLM x

/-- The form of `B − τ I`. -/
lemma qform_shift (n : ℕ) (B : ℕ → ℕ → ℝ) (τ : ℝ) (x : ℕ → ℝ) :
    qform n (fun i j => B i j - τ * (if i = j then 1 else 0)) x
      = qform n B x - τ * ∑ i ∈ Finset.range n, x i ^ 2 := by
  unfold qform
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have : ∑ j ∈ Finset.range n, (if i = j then (1 : ℝ) else 0) * x i * x j = x i ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [sq]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd hi h
  rw [← this, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **`τ* = λ_min`.** If `lam` is the minimum of the Rayleigh quotient of `B` on the first `n`
terms (the smallest eigenvalue), `lam` is the greatest `τ` for which `B − τ I` is a sum of blocks
on `b` consecutive terms. No condition on `b` other than `0 < b`. -/
theorem best_tau_of_band (b n : ℕ) (B : ℕ → ℕ → ℝ) (hsymm : ∀ i j, B i j = B j i)
    (hb : 0 < b) (hband : ∀ i j, i + b ≤ j → B i j = 0) (lam : ℝ)
    (hlow : ∀ x, lam * ∑ i ∈ Finset.range n, x i ^ 2 ≤ qform n B x)
    (hatt : ∃ x, 0 < ∑ i ∈ Finset.range n, x i ^ 2 ∧
      qform n B x = lam * ∑ i ∈ Finset.range n, x i ^ 2) :
    IsGreatest {τ | BlockSum b n B τ} lam := by
  constructor
  · refine (best_squares_of_band b n B hsymm hb hband lam).mp fun x => ?_
    rw [qform_shift]; linarith [hlow x]
  · intro τ hτ
    obtain ⟨x, hx, hxe⟩ := hatt
    have h := (best_squares_of_band b n B hsymm hb hband τ).mpr hτ x
    rw [qform_shift, hxe] at h
    by_contra hlt
    have hlt' : lam < τ := not_le.mp hlt
    nlinarith

/-- The Rayleigh minimum exists on the first `n ≥ 1` terms: `best_tau_of_band` is never vacuous.
Compactness of the unit sphere of `Fin n → ℝ`. -/
theorem exists_rayleigh_min (n : ℕ) (hn : 0 < n) (B : ℕ → ℕ → ℝ) :
    ∃ lam : ℝ, (∀ x, lam * ∑ i ∈ Finset.range n, x i ^ 2 ≤ qform n B x) ∧
      ∃ x, 0 < ∑ i ∈ Finset.range n, x i ^ 2 ∧
        qform n B x = lam * ∑ i ∈ Finset.range n, x i ^ 2 := by
  -- the sphere, in `Fin n → ℝ`
  let ext : (Fin n → ℝ) → ℕ → ℝ := fun y a => if h : a < n then y ⟨a, h⟩ else 0
  let nr : (Fin n → ℝ) → ℝ := fun y => ∑ i : Fin n, y i ^ 2
  let f : (Fin n → ℝ) → ℝ := fun y => ∑ i : Fin n, ∑ j : Fin n, B i j * y i * y j
  have hnr : ∀ y, ∑ i ∈ Finset.range n, ext y i ^ 2 = nr y := by
    intro y
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [ext]
  have hf : ∀ y, qform n B (ext y) = f y := by
    intro y
    unfold qform
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [ext]
  have hcontf : Continuous f := by
    apply continuous_finset_sum; intro i _
    apply continuous_finset_sum; intro j _
    exact (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  have hcontn : Continuous nr := by
    apply continuous_finset_sum; intro i _
    exact (continuous_apply i).pow 2
  let K : Set (Fin n → ℝ) := nr ⁻¹' {1}
  have hKclosed : IsClosed K := isClosed_singleton.preimage hcontn
  have hKbdd : K ⊆ Set.Icc (fun _ => -1) (fun _ => 1) := by
    intro y hy
    have hy1 : nr y = 1 := hy
    have hsq : ∀ i, |y i| ≤ 1 := by
      intro i
      have : y i ^ 2 ≤ nr y :=
        Finset.single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
      rw [hy1] at this
      exact (sq_le_one_iff_abs_le_one (y i)).mp this
    exact ⟨fun i => (abs_le.mp (hsq i)).1, fun i => (abs_le.mp (hsq i)).2⟩
  have hKcomp : IsCompact K := isCompact_Icc.of_isClosed_subset hKclosed hKbdd
  let i0 : Fin n := ⟨0, hn⟩
  have hKne : K.Nonempty := by
    refine ⟨fun i => if i = i0 then 1 else 0, ?_⟩
    show ∑ i : Fin n, (if i = i0 then (1 : ℝ) else 0) ^ 2 = 1
    simp
  obtain ⟨y0, hy0, hmin⟩ := hKcomp.exists_isMinOn hKne hcontf.continuousOn
  have hy01 : nr y0 = 1 := hy0
  refine ⟨f y0, fun x => ?_, ext y0, ?_, ?_⟩
  · -- homogeneity
    let y : Fin n → ℝ := fun i => x i
    have hxn : ∑ i ∈ Finset.range n, x i ^ 2 = nr y := by rw [Finset.sum_range]
    have hxq : qform n B x = f y := by
      unfold qform
      rw [Finset.sum_range]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_range]
    rw [hxn, hxq]
    have hnn : 0 ≤ nr y := Finset.sum_nonneg fun _ _ => sq_nonneg _
    rcases eq_or_lt_of_le hnn with h0 | hpos
    · -- `y = 0`
      have hy0' : ∀ i, y i = 0 := by
        intro i
        have : y i ^ 2 ≤ nr y :=
          Finset.single_le_sum (f := fun i => y i ^ 2) (fun j _ => sq_nonneg _)
            (Finset.mem_univ i)
        rw [← h0] at this
        nlinarith [sq_nonneg (y i)]
      have hf0 : f y = 0 := by
        simp only [f]
        refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
        rw [hy0' i]; ring
      rw [hf0, ← h0]; simp
    · set r := Real.sqrt (nr y) with hr
      have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r * r = nr y := Real.mul_self_sqrt hnn
      let z : Fin n → ℝ := fun i => y i / r
      have hzn : nr z = 1 := by
        simp only [nr, z, div_pow]
        rw [← Finset.sum_div]
        show nr y / r ^ 2 = 1
        rw [sq, hr2]; exact div_self hpos.ne'
      have hzf : f z = f y / (r * r) := by
        simp only [f, z]
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun j _ => ?_
        field_simp
      have hle : f y0 ≤ f z := hmin (show z ∈ K from hzn)
      rw [hzf, hr2, le_div_iff₀ hpos] at hle
      exact hle
  · rw [hnr, hy01]; exact one_pos
  · rw [hnr, hf, hy01, mul_one]


end Topimatic

