# 3. T16 → T1 · Enumerating the zeros

The replays of this section of the article: one folder per statement it establishes, then the statements one by one, with their Lean declarations and their replays. `check.py` runs the steps (levels: [README](../../README.md#run-it)).

## Folders and steps

| Folder | Step of `check.py` | Cost | What it checks |
|---|---|---|---|
| [`01_The_same_value_out_and_back/`](01_The_same_value_out_and_back/) | `compare_two_worlds` | fast | Figure 7 (§ 3, T16 → T1): the same value out and back, compared in the two worlds (compare_two_worlds.py) |

## Statement by statement

### 3. T16 → T1 · Enumerating the zeros

| Id | Statement | Status | Lean | Replay | Figures |
|---|---|---|---|---|---|
| <a id="3.1"></a>3.1 | T16 = T1: the same value, out and back | Proved | `primes_to_zeros` ([AF_17_Topimatics.lean](../../proof/Proof/8_AF/AF_17_Topimatics.lean)); `rh_of_translates_density` ([T03_01_OneWidthDensity.lean](../../proof/Proof/4_Entry_before_P/42_Density_and_rigidity/T03_01_OneWidthDensity.lean)); `rh_iff_primeSmoothedDensity_nonneg_zeta` ([T07_02_PrimePositivityCriterion.lean](../../proof/Proof/5_The_P_cycle/53_Returning_readings/T07_02_PrimePositivityCriterion.lean)); `rh_iff_signed_W` ([T16_18_Zones.lean](../../proof/Proof/2_Emergence/T16_18_Zones.lean)) | [01_The_same_value_out_and_back/compare_two_worlds.py](../../check/3_Enumerating_the_zeros/01_The_same_value_out_and_back/compare_two_worlds.py); steps: `compare_two_worlds` | Fig. 7 |
