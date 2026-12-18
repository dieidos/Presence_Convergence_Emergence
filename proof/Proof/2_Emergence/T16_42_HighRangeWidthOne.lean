/- Principal attachment: T16; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T16, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«2_Emergence».T16_36_HighRangeOne
import Proof.«2_Emergence».T16_41_LambdaTwoSynthesis

/-! High range of `Λ₂`, step 3: the two-translate form at width `S = 1`.

`LambdaTwoSynthesis.two_translates_published` at `S = 1`, with `c₀ = 10¹¹` and `hhigh` proved
(`HighRange.hhigh_one`). Still hypotheses: `PlattTrudgian` at the published height and `TrudgianS`
(the two published results), and the three families of numerical inequalities of the other ranges,
written at `S = 1`: `hnear`, `hfar` (low range) and `hstr` (straddling regime, for
`m − h < 10¹¹`). They are not proved here.

"Λ₂ ≤ 1" means: the Weil form on two translates of width 1 is nonnegative at all centres and for
all coefficients. `Λ₂` is not defined here as an infimum; the statement is nonnegativity at
width 1. -/

noncomputable section

namespace Topimatic.HighRange

open LambdaTwoSynthesis LambdaTwo

variable {ι : Type*}

/-- **Two translates at width 1**, under the two published results and the numerical inequalities
of the low and straddling ranges; the high range (`m − h ≥ 10¹¹`) is proved. -/
theorem two_translates_one (Z : Spectrum ι)
    (hPT : PlattTrudgian Z Published.H) (hTS : TrudgianS Z ThetaGap.rsTheta EmergenceBound.trudE 28)
    {d : ℝ} (hd95 : 95 ≤ d)
    (hnear : 4 * (8 * Real.exp (1 / (4 * 1 ^ 2)) * (1 + (2 * 1 ^ 2 + 1 / 4) / 1 ^ 2)
          * sNu nuTrudgian Published.H 1 d)
        ≤ Real.exp (-1) * Real.exp (-((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / 1 ^ 2)
            / (2 * 1 ^ 2 + ((28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2)))
    (hfar : 4 * (8 * Real.exp (1 / (4 * 1 ^ 2)) * (1 + (2 * Published.H ^ 2 + 1 / 4) / 1 ^ 2)
          * sNu nuTrudgian Published.H 1 d)
        ≤ Real.exp (-((2 * 28 + 33) ^ 2 + (28 + 2 * 33 + 1) ^ 2) / 1 ^ 2)
            * (1 - Real.exp (-(2 / 1))) ^ 2 / 8)
    {κ : ℝ} (hκ : 0 < κ)
    (hstr : ∀ m h : ℝ, 0 ≤ m → 0 < h → m - h < 10 ^ 11 → Published.H - d < m + h →
      2 ≤ m + h - κ * 1 ∧ 0 ≤ wLow 1 κ (m + h) ∧
      ((|m - h| + 2 * 1 ≤ Published.H - d ∧ 0 ≤ kbLow nuTrudgian 28 Published.H 33 1 d
          ∧ midBound 1 m h ^ 2 ≤ wLow 1 κ (m + h) * kbLow nuTrudgian 28 Published.H 33 1 d)
        ∨ (2 ≤ |m - h| - κ * 1 ∧ 0 ≤ wLow 1 κ |m - h|
          ∧ midBound 1 m h ^ 2 ≤ wLow 1 κ (m + h) * wLow 1 κ |m - h|)))
    (m h x y : ℝ) (hh : 0 < h) : 0 ≤ kform Z 1 m h x y :=
  two_translates_published Z hPT hTS one_pos (by linarith) hd95 hnear hfar (10 ^ 11) hhigh_one hκ
    hstr m h x y hh


end Topimatic.HighRange

