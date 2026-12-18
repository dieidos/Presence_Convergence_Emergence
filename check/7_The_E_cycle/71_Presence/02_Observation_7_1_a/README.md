# Translated certificate (dh)

The ball-arithmetic certificate of this folder was translated to English by a deterministic renaming of fields
and labels. No value was changed: every number is identical and in the same order; the JSON formatting is the original one.

| File | SHA-256 before translation | SHA-256 after translation |
|---|---|---|
| dh_balls.json | 101955219062e74646c6d3b5ee61a4ccf4c85c12a722bce3aefd1c73e5f8aa81 | 2e0c5f1d86e30cebd70925d61352535a619368d9baccede81f9a0325a51e85db |

Fields renamed in dh_balls.json: lignes → rows, Q_bas → Q_lower, Q_haut → Q_upper, passe → passes, queue_borne → tail_bound, duree_s → seconds.
Labels translated in dh_balls.json (`centre`): "paire" → "pair", "contrôle" → "control".
The values of `S` ("0,8", "0,93", "1") kept the decimal comma of the article; they were later written with a decimal point (below).

dh_balls.py writes these English field names and labels.


## Decimal points

In `dh_balls.json`, display strings written with a decimal comma were rewritten with a decimal point (0,8, 0,93 → 0.8, 0.93). No number changed.

| File | SHA-256 before | SHA-256 after |
|---|---|---|
| dh_balls.json | 2e0c5f1d86e30cebd70925d61352535a619368d9baccede81f9a0325a51e85db | 14035de37b3573af44e223b302a856a25da7dbd52117fb0a693603c27e769525 |
