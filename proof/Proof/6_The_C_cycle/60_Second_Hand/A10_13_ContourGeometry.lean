/- Second Hand (cycle C, reception); edge served: A10.
Principal attachment: A10; location: Proof.
The geometry of the panels of a contour: every point of a panel lies on the boundary of
the rectangle, a panel's displacement is at most `L/n` where `L` is the half-perimeter, and
the displacements of the flows sum to the perimeter. The boundary is compact.
Not imported by the path. -/
import Proof.«7_The_E_cycle».«72_Alicias_Hand».T15_25_AliciaContourPanels
import Proof.«6_The_C_cycle».«60_Second_Hand».T13_10_AliciaDerivativeCount

noncomputable section

namespace Topimatic.ScaledPieces
open Complex Set AliciaContourPanels AliciaVerificationRectangle

theorem mem_uIcc_affine {a b u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) : a + u*(b-a) ∈ uIcc a b := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h]; constructor <;> nlinarith [hu.1, hu.2]
  · rw [uIcc_of_ge h]; constructor <;> nlinarith [hu.1, hu.2]

theorem part_param {n j : ℕ} (hj : j < n) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    grid n j + t * (grid n (j+1) - grid n j) ∈ Icc (0:ℝ) 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hj' : (j:ℝ) + 1 ≤ n := by exact_mod_cast hj
  have e : grid n j + t * (grid n (j+1) - grid n j) = (j + t) / n := by
    simp only [grid]; push_cast; field_simp; ring
  rw [e]
  constructor
  · exact div_nonneg (by linarith [ht.1, (Nat.cast_nonneg j : (0:ℝ) ≤ j)]) hn.le
  · rw [div_le_one hn]; linarith [ht.2]

theorem part_point (s : Segment) (n j : ℕ) (t : ℝ) :
    (s.part n j).point t = s.point (grid n j + t * (grid n (j+1) - grid n j)) := by
  simp only [Segment.part, Segment.point]
  push_cast
  ring

theorem sides_on_boundary {lo hi : ℂ} {s : Segment} (hs : s ∈ sides lo hi) {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) : EF.OnBoundary lo hi (s.point u) := by
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl
  · left
    refine ⟨?_, .inl ?_⟩
    · simpa [horizontal, Segment.point] using mem_uIcc_affine (a := lo.re) (b := hi.re) hu
    · simp [horizontal, Segment.point]
  · right
    refine ⟨?_, .inr ?_⟩
    · simpa [vertical, Segment.point] using mem_uIcc_affine (a := lo.im) (b := hi.im) hu
    · simp [vertical, Segment.point]
  · left
    refine ⟨?_, .inr ?_⟩
    · have := mem_uIcc_affine (a := hi.re) (b := lo.re) hu
      rw [uIcc_comm] at this
      simpa [horizontal, Segment.point] using this
    · simp [horizontal, Segment.point]
  · right
    refine ⟨?_, .inl ?_⟩
    · have := mem_uIcc_affine (a := hi.im) (b := lo.im) hu
      rw [uIcc_comm] at this
      simpa [vertical, Segment.point] using this
    · simp [vertical, Segment.point]

theorem mem_contourParts {lo hi : ℂ} {n : ℕ} {p : Segment} (hp : p ∈ contourParts lo hi n) :
    ∃ s ∈ sides lo hi, ∃ j : Fin n, p = s.part n j := by
  obtain ⟨s, hs, hp⟩ := List.mem_flatMap.mp hp
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨s, hs, j, rfl⟩

/-- Every point of a panel lies on the boundary. -/
theorem parts_on_boundary {lo hi : ℂ} {n : ℕ} {p : Segment} (hp : p ∈ contourParts lo hi n)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : EF.OnBoundary lo hi (p.point t) := by
  obtain ⟨s, hs, j, rfl⟩ := mem_contourParts hp
  rw [part_point]
  exact sides_on_boundary hs (part_param j.isLt ht)

/-- The half-perimeter. -/
def halfPerimeter (lo hi : ℂ) : ℝ := |hi.re - lo.re| + |hi.im - lo.im|

theorem sides_dz {lo hi : ℂ} {s : Segment} (hs : s ∈ sides lo hi) :
    ‖s.dz‖ ≤ halfPerimeter lo hi := by
  simp only [sides, List.mem_cons, List.not_mem_nil, or_false] at hs
  unfold halfPerimeter
  have r0 := abs_nonneg (hi.re - lo.re)
  have i0 := abs_nonneg (hi.im - lo.im)
  rcases hs with rfl | rfl | rfl | rfl
  · simp only [horizontal, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
  · simp only [vertical, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]; linarith
  · simp only [horizontal, mul_one, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_sub_comm]; linarith
  · simp only [vertical, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    rw [abs_sub_comm]; linarith

/-- A panel's displacement is at most the half-perimeter divided by `n`. -/
theorem parts_dz {lo hi : ℂ} {n : ℕ} {p : Segment} (hp : p ∈ contourParts lo hi n) :
    ‖p.dz‖ ≤ halfPerimeter lo hi / n := by
  obtain ⟨s, hs, j, rfl⟩ := mem_contourParts hp
  have hn : (0:ℝ) < n := by exact_mod_cast (show 0 < n from Nat.pos_of_ne_zero (fun h => by
    subst h; exact j.elim0))
  have e : (grid n (j+1) - grid n j : ℝ) = 1 / n := by
    simp only [grid]; push_cast; field_simp; ring
  simp only [Segment.part, e]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity), one_div,
    inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (sides_dz hs) hn.le

/-- Distance travelled along a panel. -/
theorem part_point_sub (p : Segment) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ‖p.point t - p.point 0‖ ≤ ‖p.dz‖ := by
  simp only [Segment.point]
  have e : p.start + t * p.dz - (p.start + (0:ℝ) * p.dz) = t * p.dz := by push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

/-- The boundary of the rectangle. -/
def boundarySet (lo hi : ℂ) : Set ℂ := {s | EF.OnBoundary lo hi s}

theorem isCompact_boundary (lo hi : ℂ) : IsCompact (boundarySet lo hi) := by
  apply (isCompact_rect lo hi).of_isClosed_subset
  · have h1 : IsClosed {s : ℂ | s.re ∈ uIcc lo.re hi.re ∧ (s.im = lo.im ∨ s.im = hi.im)} :=
      ((show IsClosed (uIcc lo.re hi.re) from isClosed_Icc).preimage continuous_re).inter
        ((isClosed_eq continuous_im continuous_const).union
          (isClosed_eq continuous_im continuous_const))
    have h2 : IsClosed {s : ℂ | s.im ∈ uIcc lo.im hi.im ∧ (s.re = lo.re ∨ s.re = hi.re)} :=
      ((show IsClosed (uIcc lo.im hi.im) from isClosed_Icc).preimage continuous_im).inter
        ((isClosed_eq continuous_re continuous_const).union
          (isClosed_eq continuous_re continuous_const))
    exact h1.union h2
  · intro s hs
    exact boundary_in_rect hs

theorem lo_mem_boundary (lo hi : ℂ) : lo ∈ boundarySet lo hi :=
  .inl ⟨left_mem_uIcc, .inl rfl⟩

end Topimatic.ScaledPieces
