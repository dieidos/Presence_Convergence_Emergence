# Translated certificate (lambda2)

The ball-arithmetic certificate of this folder was translated to English by a deterministic renaming of fields.
No value was changed: every number is identical and in the same order; the JSON formatting is the original one.

| File | SHA-256 before translation | SHA-256 after translation |
|---|---|---|
| lambda2_derived.json | a0585649805018ebb20969b5ca6ecaadff2e51f64ae50333dd9e63c176ab1031 | e550b63a8695860bbabdaab31a690ca232091eea93aefce3876749f393ed6bbd |

Fields renamed in lambda2_derived.json: perte_arch → arch_loss, perte_poles → pole_loss, marge → margin.
No label was translated.

lambda2_derived.json is written by lambda2_derived.py (step `lambda2_derived`; the bound is read by the step `lambda2`). lambda2_low_straddle.py reads it (fields `S` and `B0`, unchanged).
