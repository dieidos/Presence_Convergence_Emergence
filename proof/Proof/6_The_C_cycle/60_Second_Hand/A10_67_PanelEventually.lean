/- Second Hand (cycle C, reception) and the return; edge served: A10 (soundness of a checked reading), with T15 for the panels of Alicia's Hand; part of the convergence of the boxes for the public prover.
Principal attachment: A10; location: Proof.
Used by the 33 anchors: none. -/
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_66_PanelBound
import Proof.«6_The_C_cycle».«60_Second_Hand».A10_60_ProducedBoxes

/-! # One panel, from some precision on

For the data of one panel along the filter of the public prover (a tame centre that holds `c`,
a tame step that holds `h`, tame and sound heads and last base, the radius `δ = |H|/2 + 1`, the
disc `ρ = 2^P/4`), this file proves:

* `panel_tests_eventually`: the tests of the panel in `sidePre` pass;
* `panel_widths_eventually`: the four spans of the two produced boxes are at most
  `encReal + η + 2/2^k`.

No `sorry`, no `axiom`. -/

namespace Topimatic.PublicProver
open BoxCheck Filter ScaledPieces

variable {ι : Type*} {l : Filter ι} {prec : ι → ℕ}

theorem eventually_forall_list {α : Type*} {p : α → ι → Prop} :
    ∀ (L : List α), (∀ a ∈ L, ∀ᶠ i in l, p a i) → ∀ᶠ i in l, ∀ a ∈ L, p a i
  | [], _ => .of_forall fun _ _ h => by simp at h
  | a :: L, h => by
    filter_upwards [h a List.mem_cons_self,
      eventually_forall_list L fun b hb => h b (List.mem_cons_of_mem _ hb)] with i h1 h2
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact h1
    · exact h2 b hb

/-- The radius of a panel, from its step. -/
theorem delta_ub (hp : Tendsto prec l atTop) {H : ι → CBall} {h : ℂ} (hH : CTame l prec H)
    (cH : ∀ᶠ i in l, (H i).Contains (prec i) h) :
    UB l prec (fun i => ((cnormUB (H i) / 2 + 1 : ℕ) : ℝ)) (absSum h / 2) := by
  have := ((hH.cnormUB_ub cH).natDiv (d := 2) (by norm_num)).add_const hp 1
  refine this.mono (.of_forall fun i => le_of_eq ?_) (by simp [absSum])
  push_cast
  ring

/-- `δ < ρ` and `ρ - δ ≥ 2^P/8`, from `|h| < 1/8`. -/
theorem delta_rho_eventually (hp : Tendsto prec l atTop) {δ ρ : ι → ℕ} {d : ℝ}
    (hδ : UB l prec (fun i => (δ i : ℝ)) d) (hd : d < 1 / 16) (hρ : ∀ i, ρ i = 2 ^ prec i / 4) :
    ∀ᶠ i in l, (2 : ℝ) ^ prec i ≤ 8 * ((ρ i : ℝ) - δ i) ∧ δ i < ρ i := by
  filter_upwards [hδ.eventually_lt hd, hp.eventually (eventually_ge_atTop 4)] with i a b
  have q16 : (16 : ℝ) ≤ 2 ^ prec i := by
    have : (2 : ℝ) ^ 4 ≤ 2 ^ prec i := pow_le_pow_right₀ (by norm_num) b
    norm_num at this
    exact this
  have hr : (2 : ℝ) ^ prec i / 4 - 1 ≤ ρ i := by
    rw [hρ i]
    have := Nat.lt_div_mul_add (a := 2 ^ prec i) (show 0 < 4 by norm_num)
    have h4 : 2 ^ prec i < (2 ^ prec i / 4 + 1) * 4 := by
      have := Nat.lt_succ_iff.mpr (Nat.div_mul_le_self (2 ^ prec i) 4)
      have := Nat.mod_lt (2 ^ prec i) (show 0 < 4 by norm_num)
      have := Nat.div_add_mod (2 ^ prec i) 4
      nlinarith
    have : ((2 ^ prec i : ℕ) : ℝ) < ((2 ^ prec i / 4 + 1 : ℕ) : ℝ) * 4 := by exact_mod_cast h4
    push_cast at this
    linarith
  refine ⟨by linarith, ?_⟩
  have : (δ i : ℝ) < ρ i := by linarith
  exact_mod_cast this

/-- An upper bound of the abscissa index. -/
theorem qOf_le {P ρ kk : ℕ} {C : CBall} {x : ℝ} (hC : C.re.Contains P x) {Q : ℕ}
    (hx : x + 2 * kk ≤ Q) : qOf P ρ kk C ≤ Q := by
  have hP : (0 : ℤ) < 2 ^ P := by positivity
  have q : (0 : ℝ) < 2 ^ P := by positivity
  have hlo : (C.re.lo : ℝ) ≤ x * 2 ^ P := Ball.lo_le hC
  have e := Int.ediv_mul_le (C.re.lo - ρ) hP.ne'
  set z : ℤ := (C.re.lo - ρ) / 2 ^ P
  have hz : (z : ℝ) * 2 ^ P ≤ x * 2 ^ P := by
    have : ((z * 2 ^ P : ℤ) : ℝ) ≤ ((C.re.lo - ρ : ℤ) : ℝ) := by exact_mod_cast e
    push_cast at this
    have : (0 : ℝ) ≤ ρ := Nat.cast_nonneg _
    linarith
  have hz' : (z : ℝ) ≤ x := le_of_mul_le_mul_right hz q
  have hzQ : z + 2 * (kk : ℤ) ≤ Q := by
    have : ((z + 2 * (kk : ℤ) : ℤ) : ℝ) ≤ ((Q : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  unfold qOf
  omega

variable {np M : ι → ℕ}

/-- **The tests of one panel pass.** -/
theorem panel_tests_eventually [l.NeBot] (hp : Tendsto prec l atTop) {kk N : ℕ} (hN : 1 ≤ N)
    {C H : ι → CBall} {c h : ℂ} (hC : CTame l prec C) (cC : ∀ᶠ i in l, (C i).Contains (prec i) c)
    (hH : CTame l prec H) (cH : ∀ᶠ i in l, (H i).Contains (prec i) h)
    {hsF : List (ι → HeadB)} {bs : List ℕ}
    (hhs : List.Forall₂ (fun g b => HeadTame l prec g ∧ (∀ i, (g i).n = b) ∧
        ∀ᶠ i in l, (g i).Sound (prec i) c 1) hsF bs) (hbN : ∀ b ∈ bs, b ≤ N)
    {last : ι → BaseData} (hn : ∀ i, (last i).1 = N) (hL : Tame l prec (fun i => (last i).2.2))
    (hl : ∀ᶠ i in l, (last i).Sound (prec i) c)
    {ρ : ι → ℕ} (hρ : ∀ i, ρ i = 2 ^ prec i / 4)
    (hh8 : absSum h < 1 / 8) (hlog : absSum h / 2 * Real.log N < 1)
    (hre : 4 ≤ c.re - 1 / 4 + 2 * kk) :
    ∀ᶠ i in l, (decide (cnormUB (H i) / 2 + 1 < ρ i) &&
        decide (2 ≤ qOf (prec i) (ρ i) kk (C i)) &&
        decide (((qOf (prec i) (ρ i) kk (C i) : ℤ) - 2 * kk) * 2 ^ prec i ≤ (C i).re.lo - ρ i) &&
        panelOk (prec i) (np i) (cnormUB (H i) / 2 + 1) (M i) (2 * kk) 0 (C i)
          (hsF.map (· i)) (last i) &&
        panelOk (prec i) (np i) (cnormUB (H i) / 2 + 1) (M i) (2 * kk) (0 + 1) (C i)
          (hsF.map (· i)) (last i)) = true := by
  have hδ := delta_ub hp hH cH
  have hd0 : 0 ≤ absSum h / 2 := by have := absSum_nonneg h; linarith
  have dr := delta_rho_eventually hp hδ (by linarith) hρ
  have hq := qOf_eventually hC cC (ρ := ρ) (fun i => by rw [hρ i]; exact Nat.div_mul_le_self _ 4 |>.trans_eq' (by ring)) hre
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  -- the heads
  have heads : ∀ᶠ i in l, ∀ g ∈ hsF,
      Nat.ble ((cnormUB (H i) / 2 + 1) * ((g i).L.mag + (g i).L.rad)) (2 ^ (2 * prec i)) = true := by
    have key : ∀ (gs : List (ι → HeadB)) (cs : List ℕ),
        List.Forall₂ (fun g b => HeadTame l prec g ∧ (∀ i, (g i).n = b) ∧
          ∀ᶠ i in l, (g i).Sound (prec i) c 1) gs cs → (∀ b ∈ cs, b ≤ N) →
        ∀ g ∈ gs, ∀ᶠ i in l,
          Nat.ble ((cnormUB (H i) / 2 + 1) * ((g i).L.mag + (g i).L.rad)) (2 ^ (2 * prec i)) = true := by
      intro gs cs hgs hcs
      induction hgs with
      | nil => intro g hg; simp at hg
      | @cons g b gs cs hg _ ih =>
        intro g' hg'
        rcases List.mem_cons.mp hg' with rfl | hg'
        · obtain ⟨ht, hnb, hs⟩ := hg
          have hb1 : 1 ≤ b := by
            obtain ⟨i, s⟩ := hs.exists
            rw [← hnb i]; exact s.1
          have hbN' : b ≤ N := hcs b List.mem_cons_self
          have hlb : 0 ≤ Real.log b := Real.log_nonneg (by exact_mod_cast hb1)
          have hlbN : Real.log b ≤ Real.log N :=
            Real.log_le_log (by exact_mod_cast hb1) (by exact_mod_cast hbN')
          have cL : ∀ᶠ i in l, (g' i).L.Contains (prec i) (Real.log b) :=
            hs.mono fun i s => by rw [← hnb i]; exact s.2.2.1
          have u := ht.L.magRad_ub cL
          rw [abs_of_nonneg hlb] at u
          have u' : UB l prec (fun i => (((g' i).L.mag + (g' i).L.rad : ℕ) : ℝ)) (Real.log b) := u
          exact ble_eventually hd0 hlb hδ u' (by nlinarith)
        · exact ih (fun b hb => hcs b (List.mem_cons_of_mem _ hb)) g' hg'
    exact eventually_forall_list hsF (key hsF bs hhs hbN)
  -- the `N`-term
  have cL : ∀ᶠ i in l, (last i).2.2.Contains (prec i) (Real.log N) :=
    hl.mono fun i s => by rw [← hn i]; exact s.2.2
  have uN := hL.magRad_ub cL
  rw [abs_of_nonneg hlogN] at uN
  have nt := ble_eventually hd0 hlogN hδ uN hlog
  filter_upwards [dr, hq, heads, nt] with i hdr hq' hh' hnt
  obtain ⟨q1, q2⟩ := qOf_spec hq'
  have hok : ∀ k', panelOk (prec i) (np i) (cnormUB (H i) / 2 + 1) (M i) (2 * kk) k' (C i)
      (hsF.map (· i)) (last i) = true := by
    intro k'
    simp only [panelOk, headOk, Bool.and_eq_true, List.all_eq_true, List.mem_map]
    refine ⟨?_, ?_⟩
    · rintro _ ⟨g, hg, rfl⟩
      exact hh' g hg
    · simp only [TermB.ok, nTermB, derivBN_LU, baseTB]
      exact hnt
  simp [hdr.2, q1, q2, hok]


theorem forall₂_exists_left {α β : Type*} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ x ∈ l₁, ∃ y, R x y
  | _, _, .nil, _, hx => by simp at hx
  | _, _, .cons h t, x, hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨_, h⟩
    · exact forall₂_exists_left t x hx

theorem map_n_eq {hsF : List (ι → HeadB)} {bs : List ℕ} {R : (ι → HeadB) → ℕ → Prop}
    (h : List.Forall₂ (fun g b => R g b ∧ (∀ i, (g i).n = b) ∧ True) hsF bs) (i : ι) :
    (hsF.map (· i)).map HeadB.n = bs := by
  induction h with
  | nil => rfl
  | cons hg _ ih => simp only [List.map_cons, hg.2.1 i, ih]

/-- **The widths of the two boxes of one panel.** -/
theorem panel_widths_eventually [l.NeBot] (hp : Tendsto prec l atTop) (hpi : PiTame l prec np M)
    (hM : ∀ᶠ i in l, 1 ≤ M i) {kk N Q k : ℕ} (hN : 1 ≤ N)
    {C H : ι → CBall} {c h : ℂ} (hC : CTame l prec C) (cC : ∀ᶠ i in l, (C i).Contains (prec i) c)
    (hH : CTame l prec H) (cH : ∀ᶠ i in l, (H i).Contains (prec i) h)
    {hsF : List (ι → HeadB)} {bs : List ℕ}
    (hhs : List.Forall₂ (fun g b => HeadTame l prec g ∧ (∀ i, (g i).n = b) ∧
        ∀ᶠ i in l, (g i).Sound (prec i) c 1) hsF bs)
    {last : ι → BaseData} (hn : ∀ i, (last i).1 = N) (hZ : CTame l prec (fun i => (last i).2.1))
    (hL : Tame l prec (fun i => (last i).2.2)) (hl : ∀ᶠ i in l, (last i).Sound (prec i) c)
    {ρ : ι → ℕ} (hρ : ∀ i, ρ i = 2 ^ prec i / 4)
    (hh8 : absSum h < 1 / 8) (hre : 4 ≤ c.re - 1 / 4 + 2 * kk) (hQ : c.re + 2 * kk ≤ Q)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in l,
      ((reSpan k (panelBoxes (prec i) (np i) 1 (cnormUB (H i) / 2 + 1) (ρ i) (M i) kk N
          (qOf (prec i) (ρ i) kk (C i)) k (C i) (H i) (hsF.map (· i)) (last i)).value).width : ℝ) ≤
        encReal (panelExact bs (2 * kk) N 0 1 c) h (absSum h / 2)
          (panelErrReal c bs (2 * kk) N 0 1 (absSum h / 2) +
            ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1))
          + η + 2 / 2 ^ k ∧
      ((imSpan k (panelBoxes (prec i) (np i) 1 (cnormUB (H i) / 2 + 1) (ρ i) (M i) kk N
          (qOf (prec i) (ρ i) kk (C i)) k (C i) (H i) (hsF.map (· i)) (last i)).value).width : ℝ) ≤
        encReal (panelExact bs (2 * kk) N 0 1 c) h (absSum h / 2)
          (panelErrReal c bs (2 * kk) N 0 1 (absSum h / 2) +
            ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1))
          + η + 2 / 2 ^ k ∧
      ((reSpan k (panelBoxes (prec i) (np i) 1 (cnormUB (H i) / 2 + 1) (ρ i) (M i) kk N
          (qOf (prec i) (ρ i) kk (C i)) k (C i) (H i) (hsF.map (· i)) (last i)).derivative).width : ℝ) ≤
        encReal (panelExact bs (2 * kk) N 1 1 c) h (absSum h / 2)
          (panelErrReal c bs (2 * kk) N 1 1 (absSum h / 2) + 8 *
            ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1))
          + η + 2 / 2 ^ k ∧
      ((imSpan k (panelBoxes (prec i) (np i) 1 (cnormUB (H i) / 2 + 1) (ρ i) (M i) kk N
          (qOf (prec i) (ρ i) kk (C i)) k (C i) (H i) (hsF.map (· i)) (last i)).derivative).width : ℝ) ≤
        encReal (panelExact bs (2 * kk) N 1 1 c) h (absSum h / 2)
          (panelErrReal c bs (2 * kk) N 1 1 (absSum h / 2) + 8 *
            ∑ q' ∈ Finset.Icc 2 Q, epsReal2 kk N q' (absSum (c - 1) + 1 / 4 + 1) (absSum c + 1 / 4 + 1))
          + η + 2 / 2 ^ k := by
  have hδ := delta_ub hp hH cH
  have hd0 : 0 ≤ absSum h / 2 := by have := absSum_nonneg h; linarith
  have dr := delta_rho_eventually hp hδ (by linarith) hρ
  have memF : ∀ g ∈ hsF, ∃ b, HeadTame l prec g ∧ (∀ i, (g i).n = b) ∧
      ∀ᶠ i in l, (g i).Sound (prec i) c 1 := forall₂_exists_left hhs
  have hHs : HsTame l prec (fun i => hsF.map (· i)) :=
    ⟨hsF, fun _ => rfl, fun g hg => (memF g hg).choose_spec.1⟩
  have eN : ∀ i, (hsF.map (· i)).map HeadB.n = bs := fun i =>
    map_n_eq (R := fun g _ => HeadTame l prec g) (hhs.imp fun _ _ hh => ⟨hh.1, hh.2.1, trivial⟩) i
  have soundAll : ∀ᶠ i in l, ∀ g ∈ hsF, (g i).Sound (prec i) c 1 :=
    eventually_forall_list hsF fun g hg => (memF g hg).choose_spec.2.2
  -- the ball polynomials and their exact twins
  have approx : ∀ kd, kd ≤ 2 →
      LTame l prec (fun i => panelApprox (prec i) (np i) 1 (M i) (2 * kk) kd (C i)
        (hsF.map (· i)) (last i)) ∧
      ∀ᶠ i in l, LContains (prec i) (panelApprox (prec i) (np i) 1 (M i) (2 * kk) kd (C i)
        (hsF.map (· i)) (last i)) (panelExact bs (2 * kk) N kd 1 c) := by
    intro kd hkd
    refine ⟨panelApprox_tame hp hpi hC hHs hn hZ hL 1 (2 * kk) kd, ?_⟩
    filter_upwards [cC, soundAll, hl, hM] with i hc hs hli hMi
    have := panelApprox_contains (P := prec i) (np := np i) (K := 1) (M := M i) (m := 2 * kk)
      (k := kd) hkd hMi hN hc (hs := hsF.map (· i))
      (fun g hg => by
        obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
        exact hs g' hg') (hn i) hli
    rwa [eN i] at this
  -- the remainder
  have hc1 : CTame l prec (fun i => cadd (C i) (cneg (oneC (prec i)))) := hC.add (ctame_one hp).neg
  have cc1 : ∀ᶠ i in l, (cadd (C i) (cneg (oneC (prec i)))).Contains (prec i) (c - 1) :=
    cC.mono fun i hc => by simpa [sub_eq_add_neg] using cadd_sound hc (cneg_sound (oneC_sound _))
  have uρ : UB l prec (fun i => (ρ i : ℝ)) (1 / 4) := by
    intro ε hε
    refine .of_forall fun i => ?_
    have q : (0 : ℝ) < 2 ^ prec i := by positivity
    have : ((ρ i : ℕ) : ℝ) ≤ (2 : ℝ) ^ prec i / 4 := by
      rw [hρ i]
      have := Nat.cast_div_le (α := ℝ) (m := 2 ^ prec i) (n := 4)
      push_cast at this
      exact this
    nlinarith
  have ua : UB l prec (fun i => ((cnormUB (cadd (C i) (cneg (oneC (prec i)))) + ρ i : ℕ) : ℝ))
      (absSum (c - 1) + 1 / 4) :=
    ((hc1.cnormUB_ub cc1).add uρ).mono (.of_forall fun i => le_of_eq (by push_cast; ring))
      (le_of_eq (by simp [absSum]))
  have ub : UB l prec (fun i => ((cnormUB (C i) + ρ i : ℕ) : ℝ)) (absSum c + 1 / 4) :=
    ((hC.cnormUB_ub cC).add uρ).mono (.of_forall fun i => le_of_eq (by push_cast; ring))
      (le_of_eq (by simp [absSum]))
  have hρ4 : ∀ i, 4 * ρ i ≤ 2 ^ prec i := fun i => by
    rw [hρ i]; have := Nat.div_mul_le_self (2 ^ prec i) 4; omega
  have hqr : ∀ᶠ i in l, 2 ≤ qOf (prec i) (ρ i) kk (C i) ∧ qOf (prec i) (ρ i) kk (C i) ≤ Q := by
    filter_upwards [qOf_eventually hC cC hρ4 hre, cC] with i hq hc
    exact ⟨(qOf_spec hq).1, qOf_le hc.1 hQ⟩
  have uE := epsNum_ub (kk := kk) hp hpi hN hqr
    (by have := absSum_nonneg (c - 1); linarith) (by have := absSum_nonneg c; linarith) ua ub
  -- the added errors
  have uErr : ∀ kd, kd ≤ 2 → UB l prec (fun i => (panelErr (prec i) (np i) 1
      (cnormUB (H i) / 2 + 1) (M i) (2 * kk) kd (C i) (hsF.map (· i)) (last i) : ℝ))
      (panelErrReal c bs (2 * kk) N kd 1 (absSum h / 2)) :=
    fun kd hkd => panelErr_ub hp hpi hM hkd hN hC cC hhs hn hZ hL hl hd0 hδ
  have uR2 := remBounds_snd_ub hp uE dr
  have x0 := ((uErr 0 (by norm_num)).add uE).mono
    (v := fun i => ((panelErr (prec i) (np i) 1 (cnormUB (H i) / 2 + 1)
      (M i) (2 * kk) 0 (C i) (hsF.map (· i)) (last i) +
      (remBounds (prec i) (ρ i) (cnormUB (H i) / 2 + 1)
        (epsNum (prec i) (np i) (ρ i) kk N (qOf (prec i) (ρ i) kk (C i)) (C i)) 0).1 : ℕ) : ℝ))
    (.of_forall fun i => le_of_eq (by simp [remBounds])) le_rfl
  have x1 := ((uErr 1 (by norm_num)).add uR2).mono
    (v := fun i => ((panelErr (prec i) (np i) 1 (cnormUB (H i) / 2 + 1)
      (M i) (2 * kk) (0 + 1) (C i) (hsF.map (· i)) (last i) +
      (remBounds (prec i) (ρ i) (cnormUB (H i) / 2 + 1)
        (epsNum (prec i) (np i) (ρ i) kk N (qOf (prec i) (ρ i) kk (C i)) (C i)) 0).2 : ℕ) : ℝ))
    (.of_forall fun i => le_of_eq (by push_cast; ring)) le_rfl
  obtain ⟨t0, c0⟩ := approx 0 (by norm_num)
  obtain ⟨t1, c1⟩ := approx 1 (by norm_num)
  have w0r := (enc_re_width_ub hp t0 c0 hH cH hd0 hδ x0) η hη
  have w0i := (enc_im_width_ub hp t0 c0 hH cH hd0 hδ x0) η hη
  have w1r := (enc_re_width_ub hp t1 c1 hH cH hd0 hδ x1) η hη
  have w1i := (enc_im_width_ub hp t1 c1 hH cH hd0 hδ x1) η hη
  have conv : ∀ {lo hi : ℤ} {P : ℕ} {x : ℝ} (hw : ((hi - lo : ℤ) : ℝ) ≤ (x + η) * 2 ^ P)
      {s : ℚ} (hs : s ≤ ((hi - lo : ℤ) : ℚ) / 2 ^ P + 2 / (sc k : ℚ)),
      (s : ℝ) ≤ x + η + 2 / 2 ^ k := by
    intro lo hi P x hw s hs
    have q : (0 : ℝ) < 2 ^ P := by positivity
    have hs' : (s : ℝ) ≤ ((hi - lo : ℤ) : ℝ) / 2 ^ P + 2 / 2 ^ k := by
      have := (Rat.cast_le (K := ℝ)).mpr hs
      push_cast [sc] at this ⊢
      exact this
    have : ((hi - lo : ℤ) : ℝ) / 2 ^ P ≤ x + η := by rw [div_le_iff₀ q]; exact hw
    linarith
  filter_upwards [w0r, w0i, w1r, w1i] with i a b c2 d2
  exact ⟨conv a (reSpan_boxOfEnc_width k (prec i) _), conv b (imSpan_boxOfEnc_width k (prec i) _),
    conv c2 (reSpan_boxOfEnc_width k (prec i) _), conv d2 (imSpan_boxOfEnc_width k (prec i) _)⟩


end Topimatic.PublicProver
