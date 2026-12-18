/- T15. The ζ contour witness records boxes for the regularized function
and the oriented, normalized logarithmic derivative on each straight panel.
Principal attachment: T15; location: Proof. -/
import Proof.«6_The_C_cycle».«64_Collective_reception».A12_06_RectangleResidues
import Proof.«1_Framework».T01_02_ZetaSpectrum

namespace Topimatic.AliciaContourPanels

open MeasureTheory Complex
open scoped Interval

noncomputable section

/-- Function used by the prime-side Taylor evaluator on the two contours. -/
def regularized (s : ℂ) : ℂ := (s - 1) * riemannZeta s


/-- An outward interval enclosing a coordinate at every parameter of
a unit-speed parameter interval also encloses its integral (length one). -/
theorem integrated_coordinate {g : ℝ → ℂ} (coord : ℂ →L[ℝ] ℝ) {lo hi : ℝ}
    (hc : ContinuousOn g (Set.Icc 0 1))
    (enclosed : ∀ t ∈ Set.Icc 0 1, lo ≤ coord (g t) ∧ coord (g t) ≤ hi) :
    lo ≤ coord (∫ t in (0 : ℝ)..1, g t) ∧ coord (∫ t in (0 : ℝ)..1, g t) ≤ hi := by
  have hcont : ContinuousOn g (Set.uIcc 0 1) := by simpa [Set.uIcc_of_le zero_le_one] using hc
  have hcoord : IntervalIntegrable (fun t => coord (g t)) volume 0 1 :=
    (coord.continuous.comp_continuousOn hcont).intervalIntegrable
  rw [← coord.intervalIntegral_comp_comm hcont.intervalIntegrable]
  constructor
  · simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (intervalIntegrable_const (c := lo)) hcoord (fun t ht => (enclosed t ht).1)
  · simpa using intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      hcoord (intervalIntegrable_const (c := hi)) (fun t ht => (enclosed t ht).2)

/-- The contribution recorded by the archive has already been multiplied
by the signed displacement and divided by 2πi. -/
def panelValue (start dz : ℂ) (t : ℝ) : ℂ :=
  dz * logDeriv regularized (start + t * dz) / (2 * Real.pi * I)

theorem regularized_analyticAt {s : ℂ} (hs : s ≠ 1) : AnalyticAt ℂ regularized s :=
  (show AnalyticAt ℂ (fun z : ℂ => z - 1) s by fun_prop).mul
    (ZetaSpectrum.analyticOnNhd_zeta s hs)

theorem panel_integral_real {start dz : ℂ} {lo hi : ℝ}
    (nozero : ∀ t ∈ Set.Icc (0 : ℝ) 1, regularized (start + t * dz) ≠ 0)
    (enclosed : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      lo ≤ (panelValue start dz t).re ∧ (panelValue start dz t).re ≤ hi) :
    lo ≤ (∫ t in (0 : ℝ)..1, panelValue start dz t).re ∧
      (∫ t in (0 : ℝ)..1, panelValue start dz t).re ≤ hi := by
  apply integrated_coordinate (coord := Complex.reCLM) _ enclosed
  intro t ht
  have nonzero := nozero t ht
  have ana := regularized_analyticAt (sub_ne_zero.mp (left_ne_zero_of_mul nonzero))
  have hlog : ContinuousAt (logDeriv regularized) (start + t * dz) :=
    ana.deriv.continuousAt.div ana.continuousAt nonzero
  have line : Continuous (fun u : ℝ => start + u * dz) := by fun_prop
  have along : ContinuousAt (fun u : ℝ => logDeriv regularized (start + u * dz)) t :=
    ContinuousAt.comp (g := logDeriv regularized) (f := fun u : ℝ => start + u * dz) hlog line.continuousAt
  exact ((continuousAt_const.mul along).div_const _).continuousWithinAt


/-- Start and directed displacement of a panel in the arithmetic archive. -/
structure Segment where
  start : ℂ
  dz : ℂ

def Segment.point (s : Segment) (u : ℝ) : ℂ := s.start + u * s.dz

def Segment.integral (s : Segment) (f : ℂ → ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, s.dz * f (s.point u)

/-- Reparametrization works for either orientation, including a zero-length side. -/
theorem integral_affine (s : Segment) (f : ℂ → ℂ) (a b : ℝ) :
    (Segment.mk (s.point a) ((b-a : ℝ) * s.dz)).integral f =
      ∫ u in a..b, s.dz * f (s.point u) := by
  let g := fun u : ℝ => s.dz * f (s.point u)
  have pointwise (u : ℝ) :
      ((b-a : ℝ) * s.dz) * f (s.point a + u * ((b-a : ℝ) * s.dz)) =
        (b-a) • g ((b-a)*u + a) := by
    simp only [g, Segment.point, Complex.real_smul, Complex.ofReal_sub,
      Complex.ofReal_add, Complex.ofReal_mul]
    ring_nf
  unfold Segment.integral
  simp only [Segment.point] at *
  change (∫ u in (0:ℝ)..1, ((b-a : ℝ) * s.dz) * f ((s.start + ↑a * s.dz) +
    ↑u * ((b-a : ℝ) * s.dz))) = _
  simp_rw [pointwise]
  calc
    _ = (b-a) • (∫ u in (0:ℝ)..1, g ((b-a)*u+a)) :=
      intervalIntegral.integral_smul (b-a) _
    _ = ∫ u in ((b-a)*0+a)..((b-a)*1+a), g u :=
      intervalIntegral.smul_integral_comp_mul_add g (b-a) a
    _ = _ := by simp [g,Segment.point]

def grid (n k : ℕ) : ℝ := (k : ℝ) / n

def Segment.part (s : Segment) (n k : ℕ) : Segment :=
  ⟨s.point (grid n k), ((grid n (k+1) - grid n k : ℝ) : ℂ) * s.dz⟩

def Segment.parts (s : Segment) (n : ℕ) : List Segment :=
  List.ofFn (fun k : Fin n => s.part n k)

theorem mem_parts {s : Segment} {n k : ℕ} (hk : k < n) :
    s.part n k ∈ s.parts n := by
  exact List.mem_ofFn.mpr ⟨⟨k,hk⟩,rfl⟩

private theorem segment_cover {n : ℕ} (hn : 0 < n) {u : ℝ}
    (hu : u ∈ Set.Icc 0 1) :
    ∃ k < n, ∃ t ∈ Set.Icc (0:ℝ) 1,
      u = grid n k + t * (grid n (k+1) - grid n k) := by
  have chain {a : ℕ → ℝ} {m : ℕ} (hm : 0 < m) (h : u ∈ Set.uIcc (a 0) (a m)) :
      ∃ k < m, u ∈ Set.uIcc (a k) (a (k+1)) := by
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases e : m = 0
      · subst m; exact ⟨0,by decide,h⟩
      · rcases Set.uIcc_subset_uIcc_union_uIcc (b := a m) h with h | h
        · obtain ⟨k, hk, hx⟩ := ih (by omega) h
          exact ⟨k,by omega,hx⟩
        · exact ⟨m,by omega,h⟩
  have hu' : u ∈ Set.uIcc (grid n 0) (grid n n) := by
    simpa [grid, hn.ne', Set.uIcc_of_le zero_le_one] using hu
  obtain ⟨k,hk,hx⟩ := chain hn hu'
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hx
  obtain ⟨v,hv,e⟩ := hx
  exact ⟨k,hk,v,hv,by rw [← e, AffineMap.lineMap_apply_module]; simp [smul_eq_mul]; ring⟩

theorem Segment.point_covered (s : Segment) {n : ℕ} (hn : 0 < n) {u : ℝ} (hu : u ∈ Set.Icc 0 1) :
    ∃ part ∈ s.parts n, ∃ t ∈ Set.Icc (0:ℝ) 1, s.point u = part.point t := by
  obtain ⟨k,hk,t,ht,rfl⟩ := segment_cover hn hu
  refine ⟨_, mem_parts hk, t, ht, ?_⟩
  simp [Segment.point,Segment.part]
  ring

theorem Segment.sum_parts (s : Segment) (f : ℂ → ℂ) {n : ℕ} (hn : 0 < n)
    (hc : ContinuousOn (fun u => f (s.point u)) (Set.Icc 0 1)) :
    ((s.parts n).map (fun p => p.integral f)).sum = s.integral f := by
  have bounds (i : ℕ) (hi : i ≤ n) : grid n i ∈ Set.Icc 0 1 := by
    constructor
    · dsimp [grid]; positivity
    · exact (div_le_one (by exact_mod_cast hn : 0 < (n:ℝ))).mpr (by exact_mod_cast hi)
  have hint (i : ℕ) (hi : i < n) :
      IntervalIntegrable (fun u => s.dz * f (s.point u)) volume (grid n i) (grid n (i+1)) :=
    (continuousOn_const.mul (hc.mono (Set.OrdConnected.uIcc_subset
      Set.ordConnected_Icc (bounds i hi.le) (bounds (i+1) hi)))).intervalIntegrable
  have sum := intervalIntegral.sum_integral_adjacent_intervals hint
  simp only [Segment.parts, List.map_ofFn, List.sum_ofFn, Function.comp_apply, Segment.part,
    integral_affine]
  rw [Fin.sum_univ_eq_sum_range (fun k => ∫ u in grid n k..grid n (k+1), s.dz * f (s.point u))]
  simpa [grid, hn.ne', Segment.integral] using sum


def horizontal (a b y : ℝ) : Segment :=
  ⟨(y : ℂ)*I + a, ((b-a : ℝ) : ℂ)*1⟩

def vertical (a b x : ℝ) : Segment :=
  ⟨(x : ℂ) + a*I, ((b-a : ℝ) : ℂ)*I⟩

def sides (lo hi : ℂ) : List Segment :=
  [horizontal lo.re hi.re lo.im, vertical lo.im hi.im hi.re,
   horizontal hi.re lo.re hi.im, vertical hi.im lo.im lo.re]

def contourParts (lo hi : ℂ) (n : ℕ) : List Segment := (sides lo hi).flatMap (·.parts n)

private theorem interpolate {a b x : ℝ} (hx : x ∈ Set.uIcc a b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, x = a + t * (b - a) := by
  rw [← segment_eq_uIcc, segment_eq_image_lineMap] at hx
  obtain ⟨t,ht,e⟩ := hx
  exact ⟨t,ht,by rw [← e, AffineMap.lineMap_apply_module]; simp [smul_eq_mul]; ring⟩

private theorem horizontal_covers {a b : ℝ} {z : ℂ} (hx : z.re ∈ Set.uIcc a b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, z = (horizontal a b z.im).point t := by
  obtain ⟨t,ht,e⟩ := interpolate hx
  exact ⟨t,ht,Complex.ext (by simpa [Segment.point,horizontal] using e) (by simp [Segment.point,horizontal])⟩

private theorem vertical_covers {a b : ℝ} {z : ℂ} (hy : z.im ∈ Set.uIcc a b) :
    ∃ t ∈ Set.Icc (0:ℝ) 1, z = (vertical a b z.re).point t := by
  obtain ⟨t,ht,e⟩ := interpolate hy
  exact ⟨t,ht,Complex.ext (by simp [Segment.point,vertical]) (by simpa [Segment.point,vertical] using e)⟩

theorem boundary_covered {lo hi z : ℂ} {n : ℕ} (hn : 0 < n) (hb : EF.OnBoundary lo hi z) :
    ∃ part ∈ contourParts lo hi n, ∃ t ∈ Set.Icc (0:ℝ) 1, z = part.point t := by
  have cover : ∃ side ∈ sides lo hi, ∃ u ∈ Set.Icc (0:ℝ) 1, z = side.point u := by
    rcases hb with ⟨hx,hy|hy⟩ | ⟨hy,hx|hx⟩
    · exact ⟨_, by simp [sides,hy], horizontal_covers hx⟩
    · exact ⟨_, by simp [sides,hy], horizontal_covers (Set.uIcc_comm lo.re hi.re ▸ hx)⟩
    · exact ⟨_, by simp [sides,hx], vertical_covers (Set.uIcc_comm lo.im hi.im ▸ hy)⟩
    · exact ⟨_, by simp [sides,hx], vertical_covers hy⟩
  obtain ⟨s,hs,u,hu,rfl⟩ := cover
  obtain ⟨p,hp,v,hv,e⟩ := s.point_covered hn hu
  exact ⟨p,List.mem_flatMap.mpr ⟨s,hs,hp⟩,v,hv,e⟩

theorem clear_of_parts {lo hi : ℂ} {n : ℕ} (hn : 0 < n)
    (clear : ∀ p ∈ contourParts lo hi n, ∀ t ∈ Set.Icc (0:ℝ) 1, regularized (p.point t) ≠ 0) :
    ∀ z, EF.OnBoundary lo hi z → regularized z ≠ 0 := by
  intro z hz
  obtain ⟨p,hp,t,ht,rfl⟩ := boundary_covered hn hz
  exact clear p hp t ht

private theorem horizontal_integral (a b y : ℝ) (f : ℂ → ℂ) :
    (horizontal a b y).integral f = ∫ x in a..b, f (x + y * I) := by
  simpa [horizontal,Segment.point, add_comm] using
    integral_affine (Segment.mk ((y:ℂ)*I) 1) f a b

private theorem vertical_integral (a b x : ℝ) (f : ℂ → ℂ) :
    (vertical a b x).integral f = I * ∫ y in a..b, f (x + y * I) := by
  calc
    _ = ∫ y in a..b, I * f (x + y * I) := integral_affine (Segment.mk x I) f a b
    _ = _ := intervalIntegral.integral_const_mul I _

def normalized (z : ℂ) : ℂ := logDeriv regularized z / (2 * Real.pi * I)

theorem winding_as_panels {lo hi : ℂ} {n : ℕ} (hn : 0 < n)
    (clear : ∀ p ∈ contourParts lo hi n, ∀ t ∈ Set.Icc (0:ℝ) 1, regularized (p.point t) ≠ 0) :
    ((contourParts lo hi n).map (fun p => p.integral normalized)).sum =
    EF.rectInt (logDeriv regularized) lo hi / (2*Real.pi*I) := by
  have side_cont (s) (hs : s ∈ sides lo hi) :
      ContinuousOn (fun t => normalized (s.point t)) (Set.Icc 0 1) := by
    intro t ht
    obtain ⟨p,hp,v,hv,e⟩ := s.point_covered hn ht
    have nz := clear p (List.mem_flatMap.mpr ⟨s,hs,hp⟩) v hv
    rw [← e] at nz
    have ana := regularized_analyticAt (sub_ne_zero.mp (left_ne_zero_of_mul nz))
    have hlog : ContinuousAt (logDeriv regularized) (s.point t) :=
      ana.deriv.continuousAt.div ana.continuousAt nz
    have line : Continuous s.point := by unfold Segment.point; fun_prop
    have along : ContinuousAt (fun u => logDeriv regularized (s.point u)) t :=
      ContinuousAt.comp (g := logDeriv regularized) (f := s.point) hlog line.continuousAt
    exact (along.div_const _).continuousWithinAt
  have one (s) (hs : s ∈ sides lo hi) := s.sum_parts normalized hn (side_cont s hs)
  calc
    _ = ((sides lo hi).map (fun p => p.integral normalized)).sum := by
      simp only [contourParts, sides, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      rw [one _ (by simp [sides]), one _ (by simp [sides]), one _ (by simp [sides]),
        one _ (by simp [sides])]
      simp
    _ = EF.rectInt normalized lo hi := by
      simp only [sides,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
        horizontal_integral,vertical_integral,EF.rectInt, smul_eq_mul]
      rw [intervalIntegral.integral_symm (f := fun x : ℝ => normalized (x + hi.im * I)) lo.re hi.re,
          intervalIntegral.integral_symm (f := fun y : ℝ => normalized (lo.re + y * I)) lo.im hi.im]
      ring
    _ = _ := by
      let K : ℂ := 2 * Real.pi * I
      have h (g : ℝ → ℂ) (a b : ℝ) :
          (∫ x in a..b, normalized (g x)) = (∫ x in a..b, logDeriv regularized (g x)) / K :=
        intervalIntegral.integral_div K _
      unfold EF.rectInt
      rw [h (fun x : ℝ => x + lo.im * I), h (fun x : ℝ => x + hi.im * I),
        h (fun y : ℝ => hi.re + y * I), h (fun y : ℝ => lo.re + y * I)]
      simp only [K, smul_eq_mul]
      ring

theorem Segment.parts_dz (s : Segment) (n : ℕ) :
    ((s.parts n).map Segment.dz) = List.replicate n (s.dz / (n : ℂ)) := by
  simp only [Segment.parts, List.map_ofFn]
  rw [← List.ofFn_const]
  congr 1
  funext i
  change ((grid n (i.val+1) - grid n i.val : ℝ) : ℂ) * s.dz = _
  simp [grid, div_eq_mul_inv]
  ring

theorem contourParts_dz (lo hi : ℂ) (n : ℕ) :
    (contourParts lo hi n).map Segment.dz =
      List.replicate n (((hi.re-lo.re : ℝ):ℂ) / n) ++
      List.replicate n (((hi.im-lo.im : ℝ):ℂ) * I / n) ++
      List.replicate n (((lo.re-hi.re : ℝ):ℂ) / n) ++
      List.replicate n (((lo.im-hi.im : ℝ):ℂ) * I / n) := by
  simp [contourParts,sides,Segment.parts_dz,horizontal,vertical]



end
end Topimatic.AliciaContourPanels
