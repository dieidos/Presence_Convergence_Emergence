/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_65_PanelTools
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_61_BoxWidth

/-! # The width of the enclosure of a panel

`enc_re_width_ub`, `enc_im_width_ub`: for a tame ball polynomial that holds `a` and a tame step
that holds `h`, the width of each component of `polyImage`, read over `2^P`, has upper limit

`2 (|a₁|·|h| + 2|a₂|·|h|²) + 2 (d³·H + e)`,

where `|·|` is `absSum`, `d` the upper limit of the radius `δ`, `H` the real Horner bound of the
coefficients of degree `≥ 3` and `e` the upper limit of the added error.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

/-- The real bound of the width of one component. -/
noncomputable def encReal (a : List ℂ) (h : ℂ) (d e : ℝ) : ℝ :=
  2 * (absSum (a.getD 1 0) * absSum h + 2 * absSum (a.getD 2 0) * absSum h ^ 2) +
    2 * (d ^ 3 * hornerReal d ((a.drop 3).map absSum) + e)

private theorem comp_ub [l.NeBot] (hp : Tendsto prec l atTop) {A : ι → List CBall} {a : List ℂ}
    (hA : LTame l prec A) (cA : ∀ᶠ i in l, LContains (prec i) (A i) a)
    {H : ι → CBall} {h : ℂ} (hH : CTame l prec H) (cH : ∀ᶠ i in l, (H i).Contains (prec i) h)
    {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d)
    {x : ι → ℕ} {e : ℝ} (he : UB l prec (fun i => (x i : ℝ)) e)
    (pr : CBall → Ball) (prz : ℂ → ℝ) (hpr : ∀ (z : CBall) (w : ℂ) (P : ℕ), z.Contains P w →
      (pr z).Contains P (prz w))
    (hprT : ∀ {f : ι → CBall}, CTame l prec f → Tame l prec (fun i => pr (f i)))
    (hmul : ∀ x y : ℂ, |prz (x * y)| ≤ absSum x * absSum y) :
    UB l prec (fun i => ((compHi (pr (split3 (A i)).1) (pr (cmul (prec i) (split3 (A i)).2.1 (H i)))
        (pr (cmul (prec i) (split3 (A i)).2.2.1 (cmul (prec i) (H i) (H i))))
        (tailNum (prec i) (δ i) (split3 (A i)).2.2.2 (x i)) -
      compLo (pr (split3 (A i)).1) (pr (cmul (prec i) (split3 (A i)).2.1 (H i)))
        (pr (cmul (prec i) (split3 (A i)).2.2.1 (cmul (prec i) (H i) (H i))))
        (tailNum (prec i) (δ i) (split3 (A i)).2.2.2 (x i)) : ℤ) : ℝ))
      (encReal a h d e) := by
  obtain ⟨t0, t1, t2, tr⟩ := split3_tame hp hA
  have c3 : ∀ᶠ i in l, _ := cA.mono fun i hc => split3_exact hc
  -- the constant coefficient: its radius vanishes
  have r0 : UB l prec (fun i => ((pr (split3 (A i)).1).rad : ℝ)) 0 := (hprT t0).rad_ub
  -- the linear part
  have T1 := hprT (t1.mul hp hH)
  have C1 : ∀ᶠ i in l, (pr (cmul (prec i) (split3 (A i)).2.1 (H i))).Contains (prec i)
      (prz (a.getD 1 0 * h)) := by
    filter_upwards [c3, cH] with i hc hh
    exact hpr _ _ _ (cmul_sound hc.2.1 hh)
  have u1 := T1.magRad_ub C1
  -- the quadratic part
  have T2 := hprT (t2.mul hp (hH.mul hp hH))
  have C2 : ∀ᶠ i in l, (pr (cmul (prec i) (split3 (A i)).2.2.1 (cmul (prec i) (H i) (H i)))).Contains
      (prec i) (prz (a.getD 2 0 * (h * h))) := by
    filter_upwards [c3, cH] with i hc hh
    exact hpr _ _ _ (cmul_sound hc.2.2.1 (cmul_sound hh hh))
  have u2 := T2.magRad_ub C2
  -- the tail
  obtain ⟨fs, eA, pair⟩ := ltame_pair tr (c3.mono fun i hc => hc.2.2.2)
  have hX := pabsUB_ub hp hd hδ pair
  have hX' : UB l prec (fun i => (pabsUB (prec i) (δ i) (split3 (A i)).2.2.2 : ℝ))
      (hornerReal d ((a.drop 3).map absSum)) := by simpa only [← eA] using hX
  have h0 : 0 ≤ hornerReal d ((a.drop 3).map absSum) :=
    hornerReal_nonneg hd fun y hy => by
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hy
      exact absSum_nonneg w
  have uT := tailNum_ub hp hd h0 hδ hX' he
  -- assemble
  have b1 : |prz (a.getD 1 0 * h)| ≤ absSum (a.getD 1 0) * absSum h := hmul _ _
  have b2 : |prz (a.getD 2 0 * (h * h))| ≤
      2 * absSum (a.getD 2 0) * absSum h ^ 2 := by
    have hm := absSum_mul_le h h
    have hz := absSum_nonneg (a.getD 2 0)
    have step : |prz (a.getD 2 0 * (h * h))| ≤ absSum (a.getD 2 0) * absSum (h * h) := hmul _ _
    have := mul_le_mul_of_nonneg_left hm hz
    nlinarith
  have total := (((r0.mul_const (by norm_num : (0 : ℝ) ≤ 2)).add
    (((u1.add u2).add_const hp 1).mul_const (by norm_num : (0 : ℝ) ≤ 2))).add
    (uT.mul_const (by norm_num : (0 : ℝ) ≤ 2)))
  refine total.mono (.of_forall fun i => ?_) ?_
  · have w := compHi_sub_compLo_le (pr (split3 (A i)).1) (pr (cmul (prec i) (split3 (A i)).2.1 (H i)))
      (pr (cmul (prec i) (split3 (A i)).2.2.1 (cmul (prec i) (H i) (H i))))
      (tailNum (prec i) (δ i) (split3 (A i)).2.2.2 (x i))
    have w' := (Int.cast_le (R := ℝ)).mpr w
    simp only [tailNum] at w' ⊢
    simp only [Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast, Int.cast_one,
      Int.cast_sub, Nat.cast_add, Nat.cast_one] at w' ⊢
    linarith
  · unfold encReal
    nlinarith [b1, b2]

/-- **The width of the real component of the enclosure.** -/
theorem enc_re_width_ub [l.NeBot] (hp : Tendsto prec l atTop) {A : ι → List CBall} {a : List ℂ}
    (hA : LTame l prec A) (cA : ∀ᶠ i in l, LContains (prec i) (A i) a)
    {H : ι → CBall} {h : ℂ} (hH : CTame l prec H) (cH : ∀ᶠ i in l, (H i).Contains (prec i) h)
    {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d)
    {x : ι → ℕ} {e : ℝ} (he : UB l prec (fun i => (x i : ℝ)) e) :
    UB l prec (fun i => (((polyImage (prec i) (δ i) (A i) (H i) (x i)).reHi -
      (polyImage (prec i) (δ i) (A i) (H i) (x i)).reLo : ℤ) : ℝ)) (encReal a h d e) := by
  have := comp_ub hp hA cA hH cH hd hδ he CBall.re Complex.re (fun z w P hz => hz.1)
    (fun hf => hf.1) abs_re_mul_le
  simpa [polyImage] using this

/-- **The width of the imaginary component of the enclosure.** -/
theorem enc_im_width_ub [l.NeBot] (hp : Tendsto prec l atTop) {A : ι → List CBall} {a : List ℂ}
    (hA : LTame l prec A) (cA : ∀ᶠ i in l, LContains (prec i) (A i) a)
    {H : ι → CBall} {h : ℂ} (hH : CTame l prec H) (cH : ∀ᶠ i in l, (H i).Contains (prec i) h)
    {δ : ι → ℕ} {d : ℝ} (hd : 0 ≤ d) (hδ : UB l prec (fun i => (δ i : ℝ)) d)
    {x : ι → ℕ} {e : ℝ} (he : UB l prec (fun i => (x i : ℝ)) e) :
    UB l prec (fun i => (((polyImage (prec i) (δ i) (A i) (H i) (x i)).imHi -
      (polyImage (prec i) (δ i) (A i) (H i) (x i)).imLo : ℤ) : ℝ)) (encReal a h d e) := by
  have := comp_ub hp hA cA hH cH hd hδ he CBall.im Complex.im (fun z w P hz => hz.2)
    (fun hf => hf.2) abs_im_mul_le
  simpa [polyImage] using this


end Topimatic.PublicProver
