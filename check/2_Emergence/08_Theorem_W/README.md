# Translated certificates (08_Theorem_W)

The two ball-arithmetic certificates of this folder were translated to English by a deterministic renaming of fields
and labels. No value was changed: every number is identical and in the same order; the JSON formatting is the original one.

| File | SHA-256 before translation | SHA-256 after translation |
|---|---|---|
| n4_0.51953125_1000000000.json | a266f1e8e1720cefa1c3becc2f3f5e10600fa00e55900054726b3b525784edd2 | 8de6efa05508396e55324ca8dcb1d5268bff913c57c9409669144cefa20a65fa |
| n4_0.51953125_1000000000_mu100.json | 98af507826a45433eb706c2b741be75fa7a086c2f8b589ebcef9ae5dfab67474 | 9bfc9ebdd9b159cce3c161e2c36c057de8e2ad8165f92c0c32915e57538b91d1 |

Fields renamed in both files: plan_ferme → plan_closed, noeuds → nodes, tete → head, queue → tail, crochet_C → bracket_C, crochet_H_sans_economie → bracket_H_without_saving, couvre_bas → covers_bottom, tranches → slices, somme_s → sum_s, marge → margin, passe → passed, blocs → blocks, premiers → primes, candidats → candidates, premiers_max → primes_max, echecs → failures, pire_economie → worst_saving, secondes → seconds, certifie → certified.
Field renamed in n4_0.51953125_1000000000_mu100.json only: crochet_H100_sans_economie → bracket_H100_without_saving.
Label of n4_0.51953125_1000000000_mu100.json (`note`): "slice 0 [H-100, lo1] added by n4_sn_mu100.py; slices 1 and 2 and the fields mu, d1, R_* from the original (mu* = 1,86); at mu = d1 = 100, R < 1 is proved in Lean (R_lt_one)". Its decimal comma was then replaced by a decimal point (see Decimal points below).

n4_sn.py writes these English field names. n4_sn_mu100.py reads n4_0.51953125_1000000000.json and writes n4_0.51953125_1000000000_mu100.json, both with these English field names and note.


## Decimal points

In `n4_0.51953125_1000000000_mu100.json`, display strings written with a decimal comma were rewritten with a decimal point (mu* = 1,86 → mu* = 1.86). No number changed.

| File | SHA-256 before | SHA-256 after |
|---|---|---|
| n4_0.51953125_1000000000_mu100.json | 9bfc9ebdd9b159cce3c161e2c36c057de8e2ad8165f92c0c32915e57538b91d1 | a234a9cb273e89bc57b2765f1a5c28333bc3b9b222dce11629af197a1c75822d |
