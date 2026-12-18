import Mathlib

namespace ChordStage

/-- The same sufficient cutoff remains valid at all higher cutoffs. -/
theorem reserve_persists {N M p : ℕ} {C d : ℝ} (h : N ≤ M) (hd : 0 ≤ d)
    (stage : 4*C < d*(N : ℝ)^p) : 4*C < d*(M : ℝ)^p := by
  exact stage.trans_le (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (Nat.cast_nonneg N) (by exact_mod_cast h) p) hd)

/-- The finite sum lies in [lo,hi]. Adding its analytic truncation
error preserves a strict sign if modulus and interval width are certified. -/
theorem sign_at_stage {v truncated lo hi err d : ℝ}
    (reserve : d ≤ |v|) (approx : |v-truncated| ≤ err)
    (hlo : lo ≤ truncated) (hhi : truncated ≤ hi)
    (tail : 4*err < d) (width : 4*(hi-lo) < d) :
    (0 < v ∧ 0 < lo-err) ∨ (v < 0 ∧ hi+err < 0) := by
  have bounds := abs_le.mp approx
  have he := (abs_nonneg (v-truncated)).trans approx
  by_cases h : 0 ≤ v
  · rw [abs_of_nonneg h] at reserve
    left
    constructor <;> linarith
  · rw [abs_of_neg (lt_of_not_ge h)] at reserve
    right
    constructor <;> linarith

/-- After the replay on the selected half, its zero is the zero named by
the singleton certificate on the parent chord. Either orientation is allowed. -/
theorem named_zero_in_replayed_half {f : ℝ → ℝ} {L a b R t : ℝ}
    (left : L ≤ a) (order : a ≤ b) (right : b ≤ R)
    (continuous : ContinuousOn f (Set.Icc a b))
    (signs : (f a < 0 ∧ 0 < f b) ∨ (0 < f a ∧ f b < 0))
    (unique : ∀ x ∈ Set.Icc L R, f x = 0 → x = t) : t ∈ Set.Ioo a b := by
  have root : ∃ x ∈ Set.Icc a b, f x = 0 := by
    rcases signs with h | h
    · exact intermediate_value_Icc order continuous ⟨h.1.le, h.2.le⟩
    · exact intermediate_value_Icc' order continuous ⟨h.2.le, h.1.le⟩
  obtain ⟨x, hx, hz⟩ := root
  rw [← unique x ⟨left.trans hx.1, hx.2.trans right⟩ hz]
  have ha : f a ≠ 0 := signs.elim (fun h => h.1.ne) (fun h => h.1.ne')
  have hb : f b ≠ 0 := signs.elim (fun h => h.2.ne') (fun h => h.2.ne)
  exact ⟨lt_of_le_of_ne hx.1 (fun e => ha (e ▸ hz)),
    lt_of_le_of_ne hx.2 (fun e => hb (e ▸ hz))⟩

end ChordStage
