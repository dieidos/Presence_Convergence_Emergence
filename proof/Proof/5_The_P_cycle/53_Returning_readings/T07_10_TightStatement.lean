/- Principal attachment: T7; location: Proof.
Used by the 33 anchors: none (outside the closure of the 33 anchors).
Role: support of T7, attached to its link of the schema path; not a proved step of the path. -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_07_TightRotation
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_06_ConePinchZeta

/-! The statement of the tight case, and its first cases.

* `Tight T ρ c`: a block of centres all above `T`, pairwise at distance at most `ρ`.
* `XorBlock S c`: the form of the prime matrix is nonnegative on every coefficient vector `v`.
  `TightCase N S T ρ`: this holds for every tight block of `N` terms.
* `tightCase_two_iff`: **two tight terms** ⇔ the locally taut hand (`TautOnTight`): the smoothed density
  is nonnegative at each centre and the two-term minor is nonnegative.

None of these statements proves a right-hand side; they are the exact forms of the demand. -/

noncomputable section

open Matrix Topimatic

namespace Topimatic.XorTight

open ConePinch ApproxPinchZeta EmergenceReturn RigidityFull PCEClosureAudit

variable {n m : Type*} [Fintype n] [Fintype m]

/-! ## The tight case -/

/-- A tight block above `T`: all centres are at least `T`, and any two centres are at distance
at most `ρ`. -/
def Tight (T ρ : ℝ) (c : n → ℝ) : Prop := (∀ i, T ≤ c i) ∧ ∀ i j, |c i - c j| ≤ ρ

/-- The XOR on a block: `0 ≤ quad (primeMatrix S c) v` for every coefficient vector `v`, with neither
mirror nor occurrence. The XOR of a pair is another declaration, `xorPair` (AF_25_MirrorCover). -/
def XorBlock (S : ℝ) (c : n → ℝ) : Prop := ∀ v : n → ℝ, 0 ≤ quad (primeMatrix S c) v

/-- **The tight case**: the XOR on every block of `N` terms tight above `T`. -/
def TightCase (N : ℕ) (S T ρ : ℝ) : Prop := ∀ c : Fin N → ℝ, Tight T ρ c → XorBlock S c



/-! ## Two tight terms: the locally taut hand -/

/-- The taut hand on tight pairs above `T`: the smoothed density is nonnegative at each centre and the
two-term minor is nonnegative. This is `ZeroTension.Taut`, restricted to centres `m ± h` above
`T` with gap `2|h| ≤ ρ`, and read through the primes. -/
def TautOnTight (S T ρ : ℝ) : Prop :=
  ∀ m h : ℝ, T ≤ m - |h| → 2 * |h| ≤ ρ →
    0 ≤ primeSmoothedDensity S (m + h) ∧
    (Real.exp (-(h ^ 2) / S ^ 2) * primeSmoothedDensity S m) ^ 2
      ≤ primeSmoothedDensity S (m + h) * primeSmoothedDensity S (m - h)

/-- The form on two terms, expanded. -/
lemma quad_fin_two (S : ℝ) (c v : Fin 2 → ℝ) :
    quad (primeMatrix S c) v
      = primeSmoothedDensity S (c 0) * v 0 ^ 2 + primeSmoothedDensity S (c 1) * v 1 ^ 2
        + 2 * (Real.exp (-(((c 0 - c 1) / 2) ^ 2) / S ^ 2) * primeSmoothedDensity S ((c 0 + c 1) / 2))
          * v 0 * v 1 := by
  have h00 : primeMatrix S c 0 0 = primeSmoothedDensity S (c 0) := by
    change Real.exp (-((c 0 - c 0) / 2) ^ 2 / S ^ 2) * primeSmoothedDensity S ((c 0 + c 0) / 2) = _
    rw [show (c 0 + c 0) / 2 = c 0 by ring, sub_self]
    simp
  have h11 : primeMatrix S c 1 1 = primeSmoothedDensity S (c 1) := by
    change Real.exp (-((c 1 - c 1) / 2) ^ 2 / S ^ 2) * primeSmoothedDensity S ((c 1 + c 1) / 2) = _
    rw [show (c 1 + c 1) / 2 = c 1 by ring, sub_self]
    simp
  have h01 : primeMatrix S c 0 1
      = Real.exp (-(((c 0 - c 1) / 2) ^ 2) / S ^ 2) * primeSmoothedDensity S ((c 0 + c 1) / 2) := rfl
  have h10 : primeMatrix S c 1 0
      = Real.exp (-(((c 0 - c 1) / 2) ^ 2) / S ^ 2) * primeSmoothedDensity S ((c 0 + c 1) / 2) := by
    change Real.exp (-((c 1 - c 0) / 2) ^ 2 / S ^ 2) * primeSmoothedDensity S ((c 1 + c 0) / 2) = _
    rw [show (c 1 + c 0) / 2 = (c 0 + c 1) / 2 by ring,
      show ((c 1 - c 0) / 2) ^ 2 = ((c 0 - c 1) / 2) ^ 2 by ring]
  simp only [quad, dotProduct, mulVec, Fin.sum_univ_two]
  rw [h00, h11, h01, h10]
  ring

/-- A two-variable form with nonnegative diagonal and nonnegative minor is nonnegative.
Reproves `ZeroTension.quad_nonneg` (to avoid importing `T16_30_ZeroTension`). -/
lemma quad2_nonneg {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hb : b ^ 2 ≤ a * d) (x y : ℝ) :
    0 ≤ a * x ^ 2 + d * y ^ 2 + 2 * b * x * y := by
  rcases eq_or_lt_of_le ha with ha0 | ha'
  · have hb0 : b = 0 := by
      have : b ^ 2 ≤ 0 := by rw [← ha0, zero_mul] at hb; exact hb
      nlinarith [sq_nonneg b]
    rw [← ha0, hb0]
    nlinarith [mul_nonneg hd (sq_nonneg y)]
  · have h : 0 ≤ a * (a * x ^ 2 + d * y ^ 2 + 2 * b * x * y) := by
      nlinarith [sq_nonneg (a * x + b * y), mul_nonneg (sub_nonneg.mpr hb) (sq_nonneg y)]
    exact nonneg_of_mul_nonneg_right h ha'

lemma tight_pair {T ρ m h : ℝ} (hT : T ≤ m - |h|) (hρ : 2 * |h| ≤ ρ) :
    Tight T ρ (![m + h, m - h] : Fin 2 → ℝ) := by
  have h1 := neg_abs_le h
  have h2 := le_abs_self h
  have h0 := abs_nonneg h
  refine ⟨fun i => ?_, fun i j => ?_⟩
  · fin_cases i
    · change T ≤ m + h
      linarith
    · change T ≤ m - h
      linarith
  · fin_cases i <;> fin_cases j
    · change |m + h - (m + h)| ≤ ρ
      rw [sub_self, abs_zero]; linarith
    · change |m + h - (m - h)| ≤ ρ
      rw [show m + h - (m - h) = 2 * h by ring, abs_mul, abs_two]; exact hρ
    · change |m - h - (m + h)| ≤ ρ
      rw [show m - h - (m + h) = -(2 * h) by ring, abs_neg, abs_mul, abs_two]; exact hρ
    · change |m - h - (m - h)| ≤ ρ
      rw [sub_self, abs_zero]; linarith

/-- **Two tight terms.** The XOR on every tight pair above `T` is exactly the locally taut
hand. -/
theorem tightCase_two_iff (S T ρ : ℝ) : TightCase 2 S T ρ ↔ TautOnTight S T ρ := by
  constructor
  · intro hX m h hT hρ
    have hbloc := hX ![m + h, m - h] (tight_pair hT hρ)
    have hq : ∀ v : Fin 2 → ℝ,
        0 ≤ primeSmoothedDensity S (m + h) * v 0 ^ 2 + primeSmoothedDensity S (m - h) * v 1 ^ 2
          + 2 * (Real.exp (-(h ^ 2) / S ^ 2) * primeSmoothedDensity S m) * v 0 * v 1 := by
      intro v
      have := hbloc v
      rw [quad_fin_two] at this
      have e1 : (![m + h, m - h] : Fin 2 → ℝ) 0 = m + h := rfl
      have e2 : (![m + h, m - h] : Fin 2 → ℝ) 1 = m - h := rfl
      rw [e1, e2, show (m + h - (m - h)) / 2 = h by ring,
        show (m + h + (m - h)) / 2 = m by ring] at this
      exact this
    refine ⟨?_, ?_⟩
    · have := hq ![1, 0]
      simpa using this
    · have hpoly : ∀ t : ℝ, 0 ≤ primeSmoothedDensity S (m + h) * (t * t)
          + (2 * (Real.exp (-(h ^ 2) / S ^ 2) * primeSmoothedDensity S m)) * t
          + primeSmoothedDensity S (m - h) := by
        intro t
        have := hq ![t, 1]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at this
        nlinarith [this]
      have hd := discrim_le_zero hpoly
      unfold discrim at hd
      nlinarith [hd]
  · intro hT c hc v
    obtain ⟨hlow, hclose⟩ := hc
    set mm := (c 0 + c 1) / 2 with hmm
    set hh := (c 0 - c 1) / 2 with hhh
    have habs : |hh| = |c 0 - c 1| / 2 := by
      rw [hhh, abs_div, abs_two]
    have hTm : T ≤ mm - |hh| := by
      rw [habs]
      rcases abs_cases (c 0 - c 1) with ⟨e, _⟩ | ⟨e, _⟩
      · rw [e, hmm]; linarith [hlow 1]
      · rw [e, hmm]; linarith [hlow 0]
    have hρ : 2 * |hh| ≤ ρ := by
      rw [habs]; linarith [hclose 0 1]
    have hTm' : T ≤ mm - |(-hh)| := by rw [abs_neg]; exact hTm
    have hρ' : 2 * |(-hh)| ≤ ρ := by rw [abs_neg]; exact hρ
    obtain ⟨hp0, hminor⟩ := hT mm hh hTm hρ
    obtain ⟨hp1, -⟩ := hT mm (-hh) hTm' hρ'
    have e0 : mm + hh = c 0 := by rw [hmm, hhh]; ring
    have e1 : mm - hh = c 1 := by rw [hmm, hhh]; ring
    have e1' : mm + -hh = c 1 := by rw [hmm, hhh]; ring
    rw [e0] at hp0
    rw [e1'] at hp1
    rw [e0, e1] at hminor
    rw [quad_fin_two]
    exact quad2_nonneg hp0 hp1 hminor (v 0) (v 1)

variable [DecidableEq m] [DecidableEq n]


end Topimatic.XorTight

