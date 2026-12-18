/- Principal attachment: AF; location: Proof.
Used by the 33 anchors: A9, AF, T1, T10, T8, T9. -/
import Proof.«8_AF».AF_09_HilbertRealization

/-!
# Alicia's cohomology: the Tate cohomology of the mirror on the zeros, over `ℤ`

Let `σ` be an involution of a finite set `X` (the zeros of a window, multiplicities counted, the mirror
`γ ↦ γ̄`). The group `C₂ = {1, σ}` acts on `L = ℤ^X` by `f ↦ f ∘ σ`. Its Tate cohomology is computed by
the periodic complex `L --(1 − σ)--> L --(1 + σ)--> L --(1 − σ)--> …` (palm `1 + σ`, fingers `1 − σ`):

* `Ĥ⁰ = ker(1 − σ) / im(1 + σ)` and `Ĥ¹ = ker(1 + σ) / im(1 − σ)`.
* `tate_H1_trivial`: `Ĥ¹ = 0`.
* `tate_H0_equiv`, `tate_H0_card`: `Ĥ⁰ ≃ (ℤ/2)^{Fix σ}`, of order `2^p`, `p` the number of fixed points.
* `tate_H0_full_iff`: `Ĥ⁰` has full rank (order `2^{|X|}`) exactly when `σ` is the identity.

For any `Spectrum` (ζ's included): `mirrorInv` is an involution of the indices sending each ordinate to
its conjugate, whose fixed points are exactly the zeros on the line (`mirrorInv_fixed_iff`). Hence
`rh_iff_tate_full`: RH holds exactly when every finite mirror-stable set of zeros has `Ĥ⁰` of full rank.

Bridge 3, on the values of the zeros (distinct pairs): `values_count` (`|F| = p + 2r`), `values_H0_card`,
`pairs_sup_eq_neg_index`, `pairs_unbounded`: the supremum of the free orbits of the mirror equals the
supremum of the negative index of the form (both are `#offUpper`).
On the indices the same equality fails as soon as a pair is multiple; it is not stated.

No `sorry`, no `axiom`.
-/

open Complex Topimatic

noncomputable section

namespace Topimatic.MirrorTate

/-! ## The Tate complex of an involution, over `ℤ` -/

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- A rank, to pick one point in each free orbit. -/
def rk (x : X) : ℕ := (Fintype.equivFin X x : ℕ)

omit [DecidableEq X] in
lemma rk_inj {x y : X} (h : rk x = rk y) : x = y :=
  (Fintype.equivFin X).injective (Fin.ext h)

variable (σ : X → X)

/-- The palm: the norm `1 + σ`. -/
def Nrm : (X → ℤ) →+ (X → ℤ) :=
  AddMonoidHom.mk' (fun f x => f x + f (σ x)) (fun f g => by funext x; simp only [Pi.add_apply]; ring)

/-- The fingers: the difference `1 − σ`. -/
def Dif : (X → ℤ) →+ (X → ℤ) :=
  AddMonoidHom.mk' (fun f x => f x - f (σ x)) (fun f g => by funext x; simp only [Pi.add_apply]; ring)

omit [Fintype X] [DecidableEq X] in
lemma Nrm_apply (f : X → ℤ) (x : X) : Nrm σ f x = f x + f (σ x) := rfl
omit [Fintype X] [DecidableEq X] in
lemma Dif_apply (f : X → ℤ) (x : X) : Dif σ f x = f x - f (σ x) := rfl

/-- `Ĥ⁰(C₂; ℤ^X)`. -/
abbrev H0 := (Dif σ).ker ⧸ ((Nrm σ).range.addSubgroupOf (Dif σ).ker)

/-- `Ĥ¹(C₂; ℤ^X)`. -/
abbrev H1 := (Nrm σ).ker ⧸ ((Dif σ).range.addSubgroupOf (Nrm σ).ker)


omit [DecidableEq X] in
/-- **`Ĥ¹ = 0`.** -/
theorem tate_H1_trivial (hσ : ∀ x, σ (σ x) = x) : Subsingleton (H1 σ) := by
  refine subsingleton_of_forall_eq 0 fun q => ?_
  obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective q
  rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  have hf : ∀ x, (f : X → ℤ) x + (f : X → ℤ) (σ x) = 0 := fun x => by
    have := congrFun (AddMonoidHom.mem_ker.mp f.2) x
    rw [Nrm_apply, Pi.zero_apply] at this
    exact this
  refine ⟨fun x => if rk x < rk (σ x) then (f : X → ℤ) x else 0, ?_⟩
  funext x
  rw [Dif_apply]
  have h2 := hf x
  rcases lt_trichotomy (rk x) (rk (σ x)) with hlt | heq | hgt
  · have h3 : ¬ rk (σ x) < rk (σ (σ x)) := by rw [hσ]; omega
    simp only [hlt, h3, ↓reduceIte]
    omega
  · have hx : σ x = x := (rk_inj heq).symm
    rw [hx] at h2
    simp only [hx, lt_irrefl, ↓reduceIte]
    omega
  · have h1 : ¬ rk x < rk (σ x) := by omega
    have h3 : rk (σ x) < rk (σ (σ x)) := by rw [hσ]; omega
    simp only [h1, h3, ↓reduceIte]
    omega

/-- The reduction mod 2 at the fixed points. -/
def red : (Dif σ).ker →+ ({x // σ x = x} → ZMod 2) :=
  AddMonoidHom.mk' (fun f x => (((f : X → ℤ) x.1 : ℤ) : ZMod 2))
    (fun f g => by funext x; simp [Int.cast_add])

omit [Fintype X] [DecidableEq X] in
lemma mem_ker_Dif (f : (Dif σ).ker) (x : X) : (f : X → ℤ) (σ x) = (f : X → ℤ) x := by
  have := congrFun (AddMonoidHom.mem_ker.mp f.2) x
  rw [Dif_apply, Pi.zero_apply] at this
  omega

/-- A lift of a class mod 2 on the fixed points. -/
def lift (u : {x // σ x = x} → ZMod 2) (x : X) : ℤ :=
  if h : σ x = x then ((u ⟨x, h⟩).val : ℤ) else 0

theorem red_surjective (hσ : ∀ x, σ (σ x) = x) : Function.Surjective (red σ) := by
  intro u
  have hmem : lift σ u ∈ (Dif σ).ker := by
    rw [AddMonoidHom.mem_ker]
    funext x
    rw [Dif_apply, Pi.zero_apply]
    by_cases h : σ x = x
    · rw [h, sub_self]
    · have h' : ¬ σ (σ x) = σ x := by rw [hσ]; exact fun e => h e.symm
      simp only [lift, h, h', dite_false, sub_self]
  refine ⟨⟨lift σ u, hmem⟩, ?_⟩
  funext y
  obtain ⟨x, hx⟩ := y
  show ((lift σ u x : ℤ) : ZMod 2) = u ⟨x, hx⟩
  simp only [lift, hx, dite_true, Int.cast_natCast, ZMod.natCast_zmod_val]

/-- **The kernel of the reduction is the image of the palm.** -/
theorem red_ker (hσ : ∀ x, σ (σ x) = x) :
    (red σ).ker = (Nrm σ).range.addSubgroupOf (Dif σ).ker := by
  ext f
  rw [AddMonoidHom.mem_ker, AddSubgroup.mem_addSubgroupOf, AddMonoidHom.mem_range]
  have hD := mem_ker_Dif σ f
  constructor
  · intro h0
    have hev : ∀ x, σ x = x → (2 : ℤ) ∣ (f : X → ℤ) x := by
      intro x hx
      have := congrFun h0 ⟨x, hx⟩
      simp only [red, AddMonoidHom.mk'_apply, Pi.zero_apply] at this
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp this
    refine ⟨fun x => if σ x = x then (f : X → ℤ) x / 2
      else if rk x < rk (σ x) then (f : X → ℤ) x else 0, ?_⟩
    funext x
    rw [Nrm_apply]
    by_cases hx : σ x = x
    · have := hev x hx
      simp only [hx, ↓reduceIte]
      omega
    · have hx' : ¬ σ (σ x) = σ x := by rw [hσ]; exact fun e => hx e.symm
      have hne : rk x ≠ rk (σ x) := fun e => hx (rk_inj e).symm
      have hDx := hD x
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h3 : ¬ rk (σ x) < rk (σ (σ x)) := by rw [hσ]; omega
        simp only [hx, hx', hlt, h3, ↓reduceIte]
        omega
      · have h1 : ¬ rk x < rk (σ x) := by omega
        have h3 : rk (σ x) < rk (σ (σ x)) := by rw [hσ]; omega
        simp only [hx, hx', h1, h3, ↓reduceIte]
        omega
  · rintro ⟨h, hh⟩
    funext y
    obtain ⟨x, hx⟩ := y
    simp only [red, AddMonoidHom.mk'_apply, Pi.zero_apply]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
    have := congrFun hh x
    rw [Nrm_apply, hx] at this
    exact_mod_cast (show (2 : ℤ) ∣ (f : X → ℤ) x by omega)

/-- **`Ĥ⁰ ≃ (ℤ/2)^{Fix σ}`.** -/
def tate_H0_equiv (hσ : ∀ x, σ (σ x) = x) : H0 σ ≃+ ({x // σ x = x} → ZMod 2) :=
  (QuotientAddGroup.quotientAddEquivOfEq (red_ker σ hσ).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (red σ) (red_surjective σ hσ))

/-- **`|Ĥ⁰| = 2^p`.** -/
theorem tate_H0_card (hσ : ∀ x, σ (σ x) = x) :
    Nat.card (H0 σ) = 2 ^ Nat.card {x // σ x = x} := by
  rw [Nat.card_congr (tate_H0_equiv σ hσ).toEquiv, Nat.card_fun, Nat.card_zmod]

/-- **Full rank exactly when the mirror moves nothing.** -/
theorem tate_H0_full_iff (hσ : ∀ x, σ (σ x) = x) :
    Nat.card (H0 σ) = 2 ^ Nat.card X ↔ ∀ x, σ x = x := by
  rw [tate_H0_card σ hσ]
  constructor
  · intro h x
    have hc := Nat.pow_right_injective (le_refl 2) h
    by_contra hx
    have hlt : Fintype.card {y // σ y = y} < Fintype.card X := Fintype.card_subtype_lt hx
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card] at hlt
    omega
  · intro h
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv h)]

/-! ## The mirror on the indices of a spectrum -/

variable {ι : Type*}

/-- A permutation of the indices sending each ordinate to its conjugate. -/
def mirE (Z : Spectrum ι) : ι ≃ ι := Classical.choose (RigidityAlign.exists_mirror_equiv Z)

lemma mirE_spec (Z : Spectrum ι) (i : ι) : Z.γ (mirE Z i) = (starRingEnd ℂ) (Z.γ i) :=
  Classical.choose_spec (RigidityAlign.exists_mirror_equiv Z) i

open Classical in
/-- The mirror as an involution of the indices: the identity on the line, `e` above it, `e⁻¹` below. -/
def mirrorInv (Z : Spectrum ι) (i : ι) : ι :=
  if (Z.γ i).im = 0 then i else if 0 < (Z.γ i).im then mirE Z i else (mirE Z).symm i

lemma mirrorInv_spec (Z : Spectrum ι) (i : ι) :
    Z.γ (mirrorInv Z i) = (starRingEnd ℂ) (Z.γ i) := by
  unfold mirrorInv
  split_ifs with h0 hp
  · exact (Complex.conj_eq_iff_im.mpr h0).symm
  · exact mirE_spec Z i
  · have := mirE_spec Z ((mirE Z).symm i)
    rw [Equiv.apply_symm_apply] at this
    rw [this, Complex.conj_conj]

lemma mirrorInv_im (Z : Spectrum ι) (i : ι) : (Z.γ (mirrorInv Z i)).im = -(Z.γ i).im := by
  rw [mirrorInv_spec, Complex.conj_im]

lemma mirrorInv_of_zero (Z : Spectrum ι) (i : ι) (h0 : (Z.γ i).im = 0) : mirrorInv Z i = i := by
  unfold mirrorInv
  simp only [h0, ↓reduceIte]

lemma mirrorInv_inv (Z : Spectrum ι) (i : ι) : mirrorInv Z (mirrorInv Z i) = i := by
  by_cases h0 : (Z.γ i).im = 0
  · rw [mirrorInv_of_zero Z i h0, mirrorInv_of_zero Z i h0]
  · rcases lt_or_gt_of_ne h0 with hn | hp
    · have hn' : ¬ 0 < (Z.γ i).im := by linarith
      have e1 : mirrorInv Z i = (mirE Z).symm i := by
        unfold mirrorInv; simp only [h0, hn', ↓reduceIte]
      have him := mirrorInv_im Z i
      rw [e1] at him ⊢
      have h1 : ¬ (Z.γ ((mirE Z).symm i)).im = 0 := by rw [him]; linarith
      have h2 : 0 < (Z.γ ((mirE Z).symm i)).im := by rw [him]; linarith
      unfold mirrorInv
      simp only [h1, h2, ↓reduceIte, Equiv.apply_symm_apply]
    · have e1 : mirrorInv Z i = mirE Z i := by
        unfold mirrorInv; simp only [h0, hp, ↓reduceIte]
      have him := mirrorInv_im Z i
      rw [e1] at him ⊢
      have h1 : ¬ (Z.γ (mirE Z i)).im = 0 := by rw [him]; linarith
      have h2 : ¬ 0 < (Z.γ (mirE Z i)).im := by rw [him]; linarith
      unfold mirrorInv
      simp only [h1, h2, ↓reduceIte, Equiv.symm_apply_apply]

lemma mirrorInv_fixed_iff (Z : Spectrum ι) (i : ι) : mirrorInv Z i = i ↔ (Z.γ i).im = 0 := by
  constructor
  · intro h
    have him := mirrorInv_im Z i
    rw [h] at him
    linarith
  · exact mirrorInv_of_zero Z i

/-- The mirror restricted to a mirror-stable finite set of indices. -/
def mirOn (Z : Spectrum ι) (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F) (i : F) : F :=
  ⟨mirrorInv Z i.1, hF i.1 i.2⟩

lemma mirOn_inv (Z : Spectrum ι) (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F) (i : F) :
    mirOn Z F hF (mirOn Z F hF i) = i :=
  Subtype.ext (mirrorInv_inv Z i.1)

open Classical in
/-- **Alicia's cohomology and RH:** RH holds exactly when every finite mirror-stable set of zeros has
`Ĥ⁰` of full rank, i.e. the mirror fixes every zero. -/
theorem rh_iff_tate_full (Z : Spectrum ι) :
    RiemannHypothesis ↔ ∀ (F : Finset ι) (hF : ∀ i ∈ F, mirrorInv Z i ∈ F),
      Nat.card (H0 (mirOn Z F hF)) = 2 ^ Nat.card F := by
  constructor
  · intro h F hF
    rw [tate_H0_full_iff _ (mirOn_inv Z F hF)]
    intro i
    exact Subtype.ext ((mirrorInv_fixed_iff Z i.1).mpr (pure_of_RH Z h i.1))
  · intro h
    refine RH_of_pure Z fun i => ?_
    have hF : ∀ j ∈ ({i, mirrorInv Z i} : Finset ι), mirrorInv Z j ∈ ({i, mirrorInv Z i} : Finset ι) := by
      intro j hj
      rw [Finset.mem_insert, Finset.mem_singleton] at hj
      rw [Finset.mem_insert, Finset.mem_singleton]
      rcases hj with hj | hj
      · right; rw [hj]
      · left; rw [hj, mirrorInv_inv]
    have hfull := (tate_H0_full_iff _ (mirOn_inv Z _ hF)).mp (h _ hF)
    have := congrArg Subtype.val (hfull ⟨i, Finset.mem_insert_self _ _⟩)
    exact (mirrorInv_fixed_iff Z i).mp this

end Topimatic.MirrorTate

/-! ## Bridge 3: free orbits on the values of the zeros = negative index

`neg_index_exact` counts *distinct* pairs. The bridge is therefore made on the permutation module of the
**values** `F ⊂ ℂ` (finite, conjugation-stable), not on the indices: on the indices, a pair of
multiplicity `m` gives `m` free orbits but one negative direction only. -/

namespace Topimatic.MirrorTate

open Classical

variable {ι : Type*}

/-- The mirror on a conjugation-stable finite set of values. -/
def conjOn (F : Finset ℂ) (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F) (z : F) : F :=
  ⟨(starRingEnd ℂ) z.1, hF z.1 z.2⟩

lemma conjOn_inv (F : Finset ℂ) (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F) (z : F) :
    conjOn F hF (conjOn F hF z) = z :=
  Subtype.ext (Complex.conj_conj z.1)

/-- The upper half of `F`: one point per free orbit. -/
def upperHalf (F : Finset ℂ) : Finset ℂ := F.filter (fun z => 0 < z.im)

lemma fixed_card (F : Finset ℂ) (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F) :
    Nat.card {z : F // conjOn F hF z = z} = (F.filter (fun z => z.im = 0)).card := by
  have e : {z : F // conjOn F hF z = z} ≃ {z // z ∈ F.filter (fun z => z.im = 0)} :=
    { toFun := fun x => ⟨x.1.1, Finset.mem_filter.mpr ⟨x.1.2,
        Complex.conj_eq_iff_im.mp (congrArg Subtype.val x.2)⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.mp x.2).1⟩,
        Subtype.ext (Complex.conj_eq_iff_im.mpr (Finset.mem_filter.mp x.2).2)⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- **`|F| = p_F + 2 r_F`.** -/
theorem values_count (F : Finset ℂ) (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F) :
    F.card = (F.filter (fun z => z.im = 0)).card + 2 * (upperHalf F).card := by
  have h1 := Finset.card_filter_add_card_filter_not (s := F) (fun z : ℂ => z.im = 0)
  set B := F.filter (fun z : ℂ => ¬ z.im = 0) with hB
  have h2 := Finset.card_filter_add_card_filter_not (s := B) (fun z : ℂ => 0 < z.im)
  have hu : B.filter (fun z : ℂ => 0 < z.im) = upperHalf F := by
    ext z
    simp only [hB, upperHalf, Finset.mem_filter]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, h'.ne'⟩, h'⟩
  have hl : (B.filter (fun z : ℂ => ¬ 0 < z.im)).card = (upperHalf F).card := by
    apply Finset.card_nbij' (fun z => (starRingEnd ℂ) z) (fun z => (starRingEnd ℂ) z)
    · intro z hz
      simp only [hB, upperHalf, Finset.mem_filter, Finset.mem_coe] at hz ⊢
      obtain ⟨⟨hzF, h0⟩, hp⟩ := hz
      refine ⟨hF z hzF, ?_⟩
      rw [Complex.conj_im]
      have : z.im < 0 := lt_of_le_of_ne (not_lt.mp hp) h0
      linarith
    · intro z hz
      simp only [hB, upperHalf, Finset.mem_filter, Finset.mem_coe] at hz ⊢
      obtain ⟨hzF, hp⟩ := hz
      refine ⟨⟨hF z hzF, ?_⟩, ?_⟩
      · rw [Complex.conj_im]; linarith
      · rw [Complex.conj_im]; linarith
    · intro z _; exact Complex.conj_conj z
    · intro z _; exact Complex.conj_conj z
  rw [hu] at h2
  omega

/-- **`|Ĥ⁰(F)| = 2^{|F| − 2 r_F}`.** -/
theorem values_H0_card (F : Finset ℂ) (hF : ∀ z ∈ F, (starRingEnd ℂ) z ∈ F) :
    Nat.card (H0 (conjOn F hF)) = 2 ^ (F.card - 2 * (upperHalf F).card) := by
  rw [tate_H0_card _ (conjOn_inv F hF), fixed_card F hF]
  congr 1
  have := values_count F hF
  omega

/-- The stable set spanned by finitely many points above the line. -/
def conjSpan (A : Finset ℂ) : Finset ℂ := A ∪ A.image (starRingEnd ℂ)

lemma conjSpan_stable (A : Finset ℂ) : ∀ z ∈ conjSpan A, (starRingEnd ℂ) z ∈ conjSpan A := by
  intro z hz
  simp only [conjSpan, Finset.mem_union, Finset.mem_image] at hz ⊢
  rcases hz with hz | ⟨w, hw, rfl⟩
  · exact Or.inr ⟨z, hz, rfl⟩
  · left; rw [Complex.conj_conj]; exact hw

lemma conjSpan_zeros (Z : Spectrum ι) (A : Finset ℂ) (hA : ∀ w ∈ A, w ∈ RigidityFull.offUpper Z.γ) :
    ∀ z ∈ conjSpan A, ∃ i, Z.γ i = z := by
  intro z hz
  simp only [conjSpan, Finset.mem_union, Finset.mem_image] at hz
  rcases hz with hz | ⟨w, hw, rfl⟩
  · exact (hA z hz).2
  · obtain ⟨i, hi⟩ := (hA w hw).2
    obtain ⟨j, hj⟩ := Z.conj i
    exact ⟨j, by rw [hj, hi]⟩

lemma upperHalf_conjSpan (A : Finset ℂ) (hA : ∀ w ∈ A, 0 < w.im) : upperHalf (conjSpan A) = A := by
  ext z
  simp only [upperHalf, conjSpan, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
  constructor
  · rintro ⟨hz | ⟨w, hw, rfl⟩, hp⟩
    · exact hz
    · rw [Complex.conj_im] at hp; linarith [hA w hw]
  · intro hz; exact ⟨Or.inl hz, hA z hz⟩

lemma upperHalf_le (Z : Spectrum ι) (hfin : (RigidityFull.offUpper Z.γ).Finite) (F : Finset ℂ)
    (hZ : ∀ z ∈ F, ∃ i, Z.γ i = z) : (upperHalf F).card ≤ hfin.toFinset.card := by
  apply Finset.card_le_card
  intro z hz
  simp only [upperHalf, Finset.mem_filter] at hz
  rw [Set.Finite.mem_toFinset]
  exact ⟨hz.2, hZ z hz.1⟩

/-- **Bridge 3, `r` finite: the two suprema are equal.** Free orbits of the mirror on finite sets of
zeros, and the negative index of the form on finite families of translates, are both at most
`d = #offUpper` and both reach it. This is not a family-by-family equality. -/
theorem pairs_sup_eq_neg_index (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (hfin : (RigidityFull.offUpper Z.γ).Finite) :
    (∀ F : Finset ℂ, (∀ z ∈ F, ∃ i, Z.γ i = z) → (upperHalf F).card ≤ hfin.toFinset.card) ∧
    (∃ F : Finset ℂ, (∀ z ∈ F, (starRingEnd ℂ) z ∈ F) ∧ (∀ z ∈ F, ∃ i, Z.γ i = z) ∧
      (upperHalf F).card = hfin.toFinset.card) ∧
    (∃ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)), Module.finrank ℝ V = hfin.toFinset.card ∧
      ∀ v ∈ V, v ≠ 0 → Q Z.γ (RigidityFull.Gv S (fun c : cs => (c : ℝ)) v) < 0) ∧
    (∀ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)),
      (∀ v ∈ V, v ≠ 0 → Q Z.γ (RigidityFull.Gv S (fun c : cs => (c : ℝ)) v) < 0) →
      Module.finrank ℝ V ≤ hfin.toFinset.card) := by
  have hA : ∀ w ∈ hfin.toFinset, w ∈ RigidityFull.offUpper Z.γ := fun w hw =>
    (Set.Finite.mem_toFinset hfin).mp hw
  exact ⟨fun F hZ => upperHalf_le Z hfin F hZ, ⟨conjSpan hfin.toFinset, conjSpan_stable _,
    conjSpan_zeros Z _ hA, by rw [upperHalf_conjSpan _ fun w hw => (hA w hw).1]⟩,
    (RigidityFull.neg_index_exact Z S hS hfin).1, (RigidityFull.neg_index_exact Z S hS hfin).2⟩

/-- **Bridge 3, `r` infinite:** every count `m` is reached on both sides. -/
theorem pairs_unbounded (Z : Spectrum ι) (S : ℝ) (hS : 0 < S)
    (hinf : (RigidityFull.offUpper Z.γ).Infinite) (m : ℕ) :
    (∃ F : Finset ℂ, (∀ z ∈ F, (starRingEnd ℂ) z ∈ F) ∧ (∀ z ∈ F, ∃ i, Z.γ i = z) ∧
      (upperHalf F).card = m) ∧
    ∃ (cs : Finset ℝ) (V : Submodule ℝ (cs → ℝ)), Module.finrank ℝ V = m ∧
      ∀ v ∈ V, v ≠ 0 → Q Z.γ (RigidityFull.Gv S (fun c : cs => (c : ℝ)) v) < 0 := by
  obtain ⟨t, ht, hc⟩ := hinf.exists_subset_card_eq m
  refine ⟨⟨conjSpan t, conjSpan_stable t, conjSpan_zeros Z t fun w hw => ht hw, ?_⟩,
    RigidityFull.neg_index_infinite Z S hS hinf m⟩
  rw [upperHalf_conjSpan t fun w hw => (ht hw).1, hc]

end Topimatic.MirrorTate

