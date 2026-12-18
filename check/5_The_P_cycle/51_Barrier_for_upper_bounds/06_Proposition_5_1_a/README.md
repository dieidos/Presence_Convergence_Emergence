# Translated certificate (zone)

The ball-arithmetic certificate of this folder was translated to English by a deterministic renaming of fields.
No value was changed: every number is identical and in the same order; the JSON formatting is the original one.

| File | SHA-256 before translation | SHA-256 after translation |
|---|---|---|
| zone_cert.json | 9b2c4f176469f1eac0ba364f96389860fffcce7cce3171020d629357e79b6cfc | 72f13ae6bc7fefcaf24617eaf5ad44192cc865f11fefc145cad6c4a1adaa4a5e |

Fields renamed in zone_cert.json: lignes → rows, affiche → displayed, S_haut → S_upper, S_bas → S_lower, crochet_haut → bracket_upper, crochet_bas → bracket_lower, haut_positif → upper_positive, bas_negatif → lower_negative, delta_n_haut → delta_n_upper, huit_R_B_haut → eight_R_B_upper, couverture → coverage, pente_max → max_slope, pente_ok → slope_ok, A10_moins_2B6 → A10_minus_2B6, couverture_6_10 → coverage_6_10, secondes → seconds.
No label was translated. At translation, the values of `displayed` ("1,05", "0,721", "0,465", "0,325", "0,28") kept the decimal comma of the article; they were then written with a decimal point, and the last two now read 0.326 and 0.279 (below).

zone_aligned.py writes these English field names.


## Decimal points

In `zone_cert.json`, display strings written with a decimal comma were rewritten with a decimal point (1,05, 0,721, 0,465, 0,325, 0,28 → 1.05, 0.721, 0.465, 0.325, 0.28). No number changed.

| File | SHA-256 before | SHA-256 after |
|---|---|---|
| zone_cert.json | 72f13ae6bc7fefcaf24617eaf5ad44192cc865f11fefc145cad6c4a1adaa4a5e | f34246a542b70ec8c329135729306014bad5e459ae44b1d9b502085e49e78b6e |

## Recomputed at the exact abscissa

The sum over the prime powers was computed at the decimal string of S (`repr`), the rest of the bracket at its dyadic value: the ten bracket balls did not contain the bracket at the announced abscissa (by about 10⁻¹⁵, far beyond their radius). `zone_aligned.py` now computes the whole bracket at the dyadic S, and `zone_cert.json` was recomputed. The ten signs and every `S_upper` are unchanged, and so is every number of the paper; `displayed` now reads 0.326 and 0.279, as the paper.

| File | SHA-256 before | SHA-256 after |
|---|---|---|
| zone_cert.json | f34246a542b70ec8c329135729306014bad5e459ae44b1d9b502085e49e78b6e | 9415f5531c35d95d746c718eadfa0f922a2982fcd97a5a62ebcd16cc8bc51087 |
