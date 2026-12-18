/- Principal attachment: A10; location: Proof.
Used by the 33 anchors: none; support of A10, imported by its link A10_07_Link (not a proved step of the path). -/
import Proof.«5_The_P_cycle».«53_Returning_readings».T07_24_VerdictSoundness
open Topimatic.PracticeBridge
-- zeta_single_translate: one diagonal smoothed density, S=6/5, centre in prime_reference metadata
example : verdict ⟨(26624/10000 : ℚ), (26625/10000 : ℚ)⟩ = .positive := by norm_num [verdict, positiveCheck, negativeCheck]
-- near_mirror_exact: exact synthetic vector (1,1-2^-20), M=diag(1,-1), not zeta
example : verdict ⟨(2097151/1099511627776 : ℚ), (2097151/1099511627776 : ℚ)⟩ = .positive := by norm_num [verdict, positiveCheck, negativeCheck]
-- negative_control: synthetic enclosure
example : verdict ⟨(-2 : ℚ), (-1 : ℚ)⟩ = .negative := by norm_num [verdict, positiveCheck, negativeCheck]
-- undecided_control: synthetic enclosure
example : verdict ⟨(-1/1000000000000 : ℚ), (1/1000000000000 : ℚ)⟩ = .undecided := by norm_num [verdict, positiveCheck, negativeCheck]
-- invalid_control: malformed interval
example : verdict ⟨(1 : ℚ), (-1 : ℚ)⟩ = .invalid := by norm_num [verdict, positiveCheck, negativeCheck]
example : 0 < (1 : ℝ)^2 - (1 - 1/2^20)^2 := by norm_num
