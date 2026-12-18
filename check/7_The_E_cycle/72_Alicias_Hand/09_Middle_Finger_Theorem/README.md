# Middle Finger Theorem — translated certificates

The seven ball-arithmetic certificates K_cert_S.json of this folder were translated to English by a deterministic renaming of fields.
No value was changed: every number and string value is identical and in the same order, and the original JSON formatting is kept.
The first two fingerprints are historical: they identify the files at the translation (November 2026). The fourteen K and O certificates were
regenerated since by the corrected cert_major.py; the last column gives the fingerprint of the files deposited here, as in SHA256SUMS.

| File | SHA-256 before translation (historical) | SHA-256 after translation (historical) | SHA-256 of the file deposited here |
|---|---|---|---|
| K_cert_0.2421875.json | 433f6d4458e38465f228303fba42a6384af160e97603f21b97bc87933787c203 | 3a05e003581411424667c17625937f35632cceac77a518a28c18a315fef63670 | d0058246eba51b97a3bfad335125744509355f6f54c2b7e6f0b177e869ab504a |
| K_cert_0.26953125.json | 938dfd32cef306e44036cabb32f2422ab1f543e2cc3082a0d01ab557877687b7 | 9a47e0139adb0773aee462ac2f3ede07cf20fece7f9cc5ca4a2ecef45202d373 | 9f00bfcc17ddb6100a66f782200ccc8ee5006abb292f2055a93b11140cca1083 |
| K_cert_0.2890625.json | 1cefa201893bd028f2ed9eeb25ce471b26ca6daa50fa31b4e8b4ff358611584a | cd273a162a0d0aa5d3153a9b56dee4f3bf781aedd30409e0c6ce0fd18b8b8de1 | 50be2757e4ed14d053dad8d91348f525255ff46ee3b0027980fe6d8f9a2d69bd |
| K_cert_0.3046875.json | e5b2603ab21da0cc571e15e051ca80bdd359aac2b43424f35ad25aeaeda52b56 | 4130f16069362448e15ccd29f3b187dc2f663ea9647de8ae60804e9ce900ea02 | 7460e8d59bbe83c4663942fd0d3d08deba5bb68658461b8e95fc0dace503fe1b |
| K_cert_0.3203125.json | 4ebe5e887cdc1423ae26f2ed2a2cde23f85541fbb1c5ab86e46015bd8a13e7b1 | 30d484aece8253945eb964972e4d33f8f055c27f07c1ae67cda8a48b8ddc2f1e | e1e5596c46fd7a7be5c610099c3e0e4c9315acd3080dd84fbbfa069fe745af91 |
| K_cert_0.33203125.json | 9e2a382691eb781236b1e2608f301e026e4989fb02920982eae616ac9f8713e6 | 8d5eb9349caaa2e3bcf882b96edfe454243deb546e68d24b64fed4aea8915874 | 78bca1ddee356fb9e94e201b601e7845240367e4c78e2cc634dbb35add69fe82 |
| K_cert_0.3359375.json | c8810c46b2f4ee30590104476418124c0bd2ba34d874b37803f6d54dd53ea31b | 92ba95a02dc22e9c2cb624f1a006559149d89ff250a62ef3a306d0e6d5dd4049 | 1a04ac166c9fe36e4e85fdde63a965ff4483574edf74a1ad4976ceffb7f12c7e |

Fields renamed in every K_cert_S.json: K_haut → K_upper, bas_sup → sup_low, ecart → gap, ecart_sous_u → gap_below_u, reste → remainder, reste_sous_u → remainder_below_u, queue → tail, ancre → anchor, secondes → seconds.
Unchanged fields: S, K, inf_P, A_plus, k, J. No string value needed translation (they are ball enclosures).

# Translated certificates (O_cert)

The seven ball-arithmetic certificates O_cert_S_12.json were translated the same way: deterministic renaming of fields,
every value identical and in the same order, original JSON formatting kept.

| File | SHA-256 before translation (historical) | SHA-256 after translation (historical) | SHA-256 of the file deposited here |
|---|---|---|---|
| O_cert_0.2421875_12.json | 74c916bf957b045587ae6e0343be898c4cfeae9bd42a2260e4b36ec7f612f6de | 2b6c9024d0b763b21c9b2e08c67556948d4c4f8384f793854d4f61267a8a26fa | d055947e198cb163bea1a9421e184cd329ae7ac659ec8af3e84f397acd4c9208 |
| O_cert_0.26953125_12.json | 099a480c7c7971e25a7fb933b9ade22afa9ef19b252b08cdc7cbae2101d672f2 | a8ea23b167addc098c77d4dce4175bec8ae1247c3f218028f48171f7c4837217 | acf7e20a1c728f7acafc9fc1ebcfe736826e9800cd7982b82d4e800bb8b58c6f |
| O_cert_0.2890625_12.json | 1ba6999a84e55ddcfff977c556dea834f78ce5a5ce46bd1f5c83b62faaba8e8d | c091efe8b4a1356ef41673d4e06c81c6387ca3b11ad71d798f7bd3bbaf8531d7 | 4c8f90548f2eb3e2ef71e26dac2e9226a393d778c752118f6848fab51da7972e |
| O_cert_0.3046875_12.json | 6b14cbdfb4eaa9883fdce4b1918ea6131d3da8a0700b7e76d4c970b3b22c864b | 1df9e3ee076149c54917c77c2b560d6bc02d7d68e40e2433122a98a53323946a | 937214e283a7cd6a7de2f6485450f8a4fa85467b54a7c0dbc78e84d954e39953 |
| O_cert_0.3203125_12.json | 3cf4ff8758d4f3ff9ed1d7bf00d3ab81a0f183c06fe8a2d59d050b273c6089a5 | 3098e368d84e6c6bca068aed65c437c443abf259917f58b633aced8accd13dee | 9642fe6de4d75acac67490c5057bfc309a60e3eafdefe42f0946f4e247e0061d |
| O_cert_0.33203125_12.json | 7fd07d99a2c5a8b1502ca828095325c02f511478ab5a44a50e840a17a5ee56cd | 9bd3e4802fbc7407caba9c24d0e64939b96caa6b32fa20b8402fc65c76476dc1 | 2b46844671990e2630d002d64e8e699ac7a493ca7ef09c219c7145579455d329 |
| O_cert_0.3359375_12.json | 0fe96b03414524eb9ecd3cafd4b4f5c63388dcc1675cd52374e7c216cff546a2 | 9a4b0091dc40c253f6e44c6d0c9c7365af4a7afca5f2e76549f99ee41a5b5602 | e268a9b0e43ec58c60ee059a0dc78460988863d05eb8005e67f6126a2007c90c |

Fields renamed in every O_cert_S_12.json: K_haut → K_upper, r_brut → r_raw, marge → margin, marge_dessous → margin_below, dessous_negatif → below_negative, r_centieme → r_hundredth, marge_centieme → margin_hundredth, espacements → spacings, seuil_L5 → threshold_L5, seuil_Lu → threshold_Lu, secondes → seconds.
Unchanged fields: S, m, Y, R, E, D, r (and the delta fields "0.28" ... "0.49"), L_u, O_Lu, O_5. No string value needed translation.

cert_major.py writes these English field names (K and O modes) and reads K_upper from K_cert_S.json (O mode).
Order: pilot_major.py phases; cert_major.py K S 7; cert_major.py O S 0.28,0.3,0.35,0.4,0.45,0.49 12.

## Scripts by role

**The theorem at H.**
- [`major.py`](major.py): Major theorem (§ 8.3): the negative part O of the other zeros off the line, in double precision.
- [`major_run.py`](major_run.py): Major theorem: separation r(δ) under (Sep), gap Δ(δ) under (Gap), threshold "no other zero off the line within L = 5".

**Certificates in balls.**
- [`cert_major.py`](cert_major.py): In balls. K(S), upper bound of k_S on [H, H + 10], X = 10^8; O by cells, exact sup weight; r and threshold.
- [`upper_cert.py`](upper_cert.py): K(S): certified upper bound of k_S(c) for c ∈ [H, H+L], H = 3 000 175 332 800, L = 10, X = 10⁸ (Major theorem, § 8.3).

**Double-precision pilot.**
- [`pilot_major.py`](pilot_major.py): Pilot, in doubles. K(S) on [H, H + 10] and O, r, S_m, delta*. Decides nothing.

## Layout

- [`certificates/`](certificates/): the 14 certificates K_cert_* and O_cert_*_12 (cert_major.py)
- [`data/`](data/): the inputs of major_run.py and upper_cert.py
