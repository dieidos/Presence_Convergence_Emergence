# Observation 7.4.b — translated certificates

The three ball-arithmetic certificates of this folder were translated to English by a deterministic translation of one
label. No value was changed: every number is identical and in the same order; the JSON formatting is the original one.

| File | SHA-256 before translation | SHA-256 after translation |
|---|---|---|
| cert_triples_rt_windows.json | aee781021eb3dcfd3e6819400c9b8c31c3b2c107db7d83b144e1769a0391fbdc | ec4d4231c53194057e06c74d8797cd25b31097222f2f7b6a341676c440a1656f |
| cert_triples_rt_stretches.json | 8394de567678f6d486436f753c4b66991db32a41ec75226521f0cd7e76d38567 | 5505f8dace01f16b09b8db68fb7585a97d34ef5bd567b5390841e729fcd5dcfb |
| triples_rt_T1000_N360.json | caa21f6fb490f3dba035acb935628f98a3dd8cd81ebf8bc9a4e8af94d7efd975 | a29474f42dd0593e50b7b3836a331482c5213a5347f820d1284657bebbe48438 |

Label translated in the three files (`hypothesis`): "aucune sur la libm (rtrig, log en boules, theta_X)" → "none on the libm (rtrig, log in balls, theta_X)".

cert_triples.py (modes windows and stretches) and long.py write this English label.

## The long stretch at T = 5000 (360 wheels)

`long.py` takes the side of the squares as a third argument (default 3; the output of a side other than 3 is named `…_k<k>.json`). With the default, it writes `triples_rt_T1000_N360.json` exactly as before.

| File | Command | SHA-256 |
|---|---|---|
| triples_rt_T5000_N360.json | `python long.py 5000 360` (squares of 3) | 55808b37144a99b62825990b795ec471e2da07e9ffc112c2e1d48d5312b60d59 |
| triples_rt_T5000_N360_k4.json | `python long.py 5000 360 4` (squares of 4) | f512c46fee00472de92139442b3cbf1328854433b519827faafd1e50bb086804 |
| export_long_T5000_N360.json | the export of the band entries in balls, read by the Lean certificate of § 7.4.b (centres and width of the stretch; the same for squares of 3 and of 4) | 7047bc357d36f15839e81003c78790c4c65da9f7c8fc28e71016b13c9dcdc83b |

With squares of 3, the blocks are positive definite but the row bound beyond the squares exceeds τ: the certified lower bound is negative (τ = 0.0035414, row bound 0.0045649, lower bound −0.0010236). With squares of 4, the certified lower bound is 0.0032060.

`export_long.py`, `proto_long.py` and `gen_long_lean.py` rebuild from the two triples files the Lean instances of these stretches, `T12_27_BandStretch360T1000` (blocks on three wheels) and `T12_28_BandStretch360T5000` (blocks on four wheels) of `proof/Proof/7_The_E_cycle/74_Band_squares/`, byte for byte; the Lean kernel then checks W ⪰ μ I on them (μ = 0.0031423 at T = 5000).

## Scripts by role

**Library.**
- [`cert_lib_rt.py`](cert_lib_rt.py): Bounds logarithms in Arb and evaluates the trigonometric and exponential terms with explicit rounding and truncation bounds.
- [`rtrig.py`](rtrig.py): cos, sin, exp certified in double: no assumption on the libm.

**Certificates of the band squares.**
- [`cert_triples.py`](cert_triples.py): Certifies a decomposition of the prime-side Weil form into positive blocks on three consecutive wheels.
- [`band.py`](band.py): Best squares on a band: 24 wheels; for each window, the best band certificate for k = 2, 3, 4, 6, 8, 12 and λ_min.
- [`high.py`](high.py): Computes triples from the zeros at T = 10^j for j = 5 through 9.
- [`high2.py`](high2.py): Repeats the zeros-side computation at T = 1.37 × 10^j and 2.9 × 10^j for j = 5 through 9.
- [`long.py`](long.py): A long stretch certified in triples (T = 1000, 360 wheels by default), then the primes regenerated from the blocks alone.
- [`riccati.py`](riccati.py): Eliminates the band wheel by wheel by block LDLᵀ, retaining the 2 × 2 Schur complement on the last two wheels.

**Gram certificate in band, long stretches.**
- [`export_long.py`](export_long.py): Export of a long stretch of § 7.4.b (360 wheels), for the Gram certificate in band.
- [`proto_long.py`](proto_long.py): Prototype (exact integers) of the band Gram certificate on a long stretch (export_long_T*_N*.json).
- [`gen_long_lean.py`](gen_long_lean.py): Writes the Lean instance of a long stretch of § 7.4.b (360 wheels) from cert_long_T*_N*.json

**Negative controls for T12.** Each file below alters one entry of a certificate. Its test succeeds when the kernel rejects that alteration.
- [`NegBandWin.lean`](lean/NegBandWin.lean): Band squares, adapted prime-side family, q = 3.
- [`NegLong1000.lean`](lean/NegLong1000.lean): Stretch at T = 1000, 360 wheels, q = 3.
- [`NegLong5000.lean`](lean/NegLong5000.lean): Stretch at T = 5000, 360 wheels, q = 4.
- [`NegStr120T1000.lean`](lean/NegStr120T1000.lean): Stretch at T = 1000, 120 wheels, q = 3.
- [`NegStr120T5000.lean`](lean/NegStr120T5000.lean): Stretch at T = 5000, 120 wheels, q = 3.

## Layout

- [`lean/`](lean/): the five negative controls (gram_negative_*)
- [`results/`](results/): the nine outputs (band, high, high2, the certified triples and the long stretches)
- [`data/`](data/): the inputs (weil_scale.json)
