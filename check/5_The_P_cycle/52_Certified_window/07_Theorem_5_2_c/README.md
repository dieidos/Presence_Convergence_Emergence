# Theorem 5.2.c — translated certificates

The 49 certificates of this folder (ball arithmetic, and the stored window chain) were translated to English by a deterministic renaming of fields
and of the few text labels listed below. No value was changed: every number is identical and in the same order, and the
layout is that of the original files (json indent 1, CRLF line ends, no final newline).
The two translation fingerprints are historical (translation of November 2026). Some certificates were regenerated since by the corrected scripts (rigorous
heap maxima); the column "deposited here" gives the fingerprint of the files of this folder, as in SHA256SUMS.

## Field map

The same French field has the same English name in every file.

| French field | English field |
|---|---|
| Q_tete | Q_head |
| U_ecart | U_gap |
| a_clos | a_closed |
| aboutit | succeeds |
| ancien | old |
| ancre | anchor |
| arches_positives_seules | arches_positive_alone |
| au_bord_S_sqrt2 | at_edge_S_sqrt2 |
| cellules | cells |
| cond_lobe | lobe_cond |
| cond_premier_lobe | first_lobe_cond |
| cran_dessous_negatif | notch_below_negative |
| croise | cross |
| croises | cross_blocks |
| croises_max | max_cross |
| delta_min_detecte | delta_min_detected |
| densite | density |
| duree | duration |
| duree_sommes | sums_duration |
| duree_table | table_duration |
| ecart_sup | sup_gap |
| echecs_avant | failures_before |
| effet_a2000_sur_A | a2000_effect_on_A |
| effet_crochet_sur_A | bracket_effect_on_A |
| faux_zero | fake_zero |
| fenetre | window |
| fenetres | windows |
| fin | fine |
| fin_a2000 | fine_a2000 |
| forme | form |
| g_brut | g_raw |
| largeur_finale | final_width |
| lignes | rows |
| marge | margin |
| marge_cran_dessous | margin_notch_below |
| marge_sup_u | margin_above_u |
| milieu | midpoint |
| negatif_certifie | certified_negative |
| nom | name |
| passe | passed |
| pente_cout | slope_cost |
| pente_gain | slope_gain |
| pente_ok | slope_ok |
| pic | peak |
| pic_d | peak_d |
| pic_y | peak_y |
| plus_faible | weakest |
| plus_longue | longest |
| poids | weight |
| premiere | first_arch |
| queue | tail |
| rayon | radius |
| rayon_max | max_radius |
| regle_tenue | rule_held |
| rejeu | replay |
| repli | fallback |
| reste | remainder |
| reste_sous_u | remainder_below_u |
| resultats | results |
| roues | wheels |
| secondes | seconds |
| sup_bas | sup_low |
| sup_sous_u | sup_below_u |
| trapeze | trapezoid |
| une_roue | one_wheel |
| verif_psi_quart | check_psi_quarter |

Window bounds: in a dict that has the field `de` (from), `de` → `start` and `a` (to) → `end`. The field `a` keeps its name
everywhere else (defect cell, mode a of n1_r3.py).

## Labels translated

- `tail` in the nine t3/cert_*.json: "avec -psi f" → "with -psi f".
- `form` in the three overnight/m_*_free.json: "libre" → "free"; `name`: "m_T_0.49_hat_libre" → "m_T_0.49_hat_free".
- `position` in t3/cert_0.5_10000000_R1.json: "vecteur faible" → "weak vector" ("centre" unchanged).
- `source` in overnight/gw_w2.json: "cert_poids_gw_sommes.json" → "cert_weights_gw_sums.json" (the sums file of an unpublished step).
- tour_phases_E.json, `stop`: "chain stopped by resource: dyadic step 2^-13; the pointwise margin vanishes (linear extrapolation) near S = 0,3110".
- tour_phases_E.json, `replay` (was `rejeu`): "4 November 2026, window_tour_mp.py corrected, STOP_AT = 0,312235; the last row has only the
  refinement at margin > 0 (1 104 points, margin 0,0031), the old version had pushed it to 1 301 points (margin 0,755)."
  The decimal commas (0,3110; 0,312235; 0,0031; 0,755) and the spaced thousands (1 104; 1 301) of these two texts are kept as written.

## Files

| File | Original name | SHA-256 before translation (historical) | SHA-256 after translation (historical) | SHA-256 of the file deposited here | Fields renamed |
|---|---|---|---|---|---|
| cert_laws_g0.json | cert_lois_g0.json | 8aea2e56115d0a2663d3349aef95f200716d2bb6ac597e467109eae27a3f564f | 2c274228f0e5f4d41e9119ac7021ca7e8603987e88f928d3bc7defbb013c6b72 | 57714756b320ee6e83fd5ab7e8a6b107953d1a13fb3ca163b1a4b07be5fe4777 | Q_tete, U_ecart, a_clos, ancien, cran_dessous_negatif, densite, duree, effet_a2000_sur_A, effet_crochet_sur_A, fin, fin_a2000, marge, marge_cran_dessous, marge_sup_u, nom, pente_cout, pente_gain, pente_ok, queue, resultats, verif_psi_quart |
| cert_laws_gw_close.json | cert_lois_gw_close.json | 886504d7b0013900fd22cd83fe1a4789b111174c28645d74e5da96aea0c98242 | 1d7873777f9a965d4c912fd14e7fe01d8174d50f72725327d5f9e4f0faa25d8e | 7a0cfb0179830e84f39df228750c38e0cc041034f529b4766a6f211c2dae6a1a | Q_tete, U_ecart, a_clos, ancien, ancre, cran_dessous_negatif, densite, duree, ecart_sup, effet_a2000_sur_A, effet_crochet_sur_A, fin, fin_a2000, largeur_finale, marge, marge_cran_dessous, marge_sup_u, nom, queue, reste, reste_sous_u, resultats, sup_bas, sup_sous_u, verif_psi_quart |
| cert_weights_g0.json | cert_poids_g0.json | 095676ec4812567f8ec68e02b91bbd1d9aa8c19d848ed3227c98d9d852ae3977 | 992612583decf124b410a762a71b7fcc423a596e277d9a8558cc227af10c725c | fbafc5261b68e00b79f84667528d625e89f04642c697cead9d70a2f6b2694068 | Q_tete, a_clos, cond_premier_lobe, cran_dessous_negatif, densite, duree_table, lignes, marge, marge_cran_dessous, marge_sup_u, nom, pente_cout, pente_gain, pente_ok, queue |
| tour_phases_E.json | tour_phases_E.json | c72aa166946b4e978bef8041dc997259e4474a698bd0940a6e5bf68416494eda | ef1433f2351a8235a9699b7b203666e4a5978d41da5138ed7839e1e830c1b9e4 | ef1433f2351a8235a9699b7b203666e4a5978d41da5138ed7839e1e830c1b9e4 | rejeu |
| overnight/gw_a0.2.json | nuit/gw_a0.2.json | 688512980943469d55e5f7028ce79d3a12db2e2fc3df6fa9fff1a82a46522148 | eb10dbf959f4f0434eb0da454509cbf805ccde23b6403fa243fa4b920aebb076 | 078806e8f84683dce9b0a74efa6f04ae1d44a395dbf6df648c4a6be8906b4456 | Q_tete, ancre, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, duree_sommes, ecart_sup, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, reste, reste_sous_u, sup_bas, sup_sous_u, trapeze |
| overnight/gw_a0.3.json | nuit/gw_a0.3.json | 950830df0e2cd27f0cf5a77523508ed514606276c0b9513f30c0408b52e71bd3 | 26c9d8b7746e0a9fe81056bff826d5a54f5b51e2331d50fd802de63344553f9f | eee119e7f32edbad26529a12ba90f98e11031effba0c92c65c04019d93bfb771 | Q_tete, ancre, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, duree_sommes, ecart_sup, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, reste, reste_sous_u, sup_bas, sup_sous_u, trapeze |
| overnight/gw_a0.4.json | nuit/gw_a0.4.json | 6461525fbf46a3bdb059986455d8680db0f4f9bf1f092545a89c32d2a2a34b77 | db149f20d6e5981f5516e21dfd1e2ee528011defca8d485944bb4ec81951be2a | 8bcf0022c5cb175863484959045c2501ca966f99684e283c4055ac16f5b853c1 | Q_tete, ancre, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, duree_sommes, ecart_sup, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, reste, reste_sous_u, sup_bas, sup_sous_u, trapeze |
| overnight/gw_a0.49.json | nuit/gw_a0.49.json | 0378a5cf2648d3972a397cf3033cadb25aea6dd5805a15b865aba2cb8641de6f | a6f50a464818a29af96c954fc2bfc3d876cd8b4540e2a6491a27884f1f6ab159 | 1aed389b9d15ddb663f228fb255b57ef3fbd06f0167c1355603b6d731419db15 | Q_tete, ancre, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, duree_sommes, ecart_sup, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, reste, reste_sous_u, sup_bas, sup_sous_u, trapeze |
| overnight/gw_w2.json | nuit/gw_w2.json | 3629f31e2768e572e64d17618a9bb87232c5f68230f95f014f3c84fccd84e857 | 15ac3cefa02b9c362bcd6f8db4bad87cc78bfac0fb1e18f0a881a01940684194 | 276867157bd7455e79239450c9bd1b4540fb3fac19ad1aea084f16d19f2b35f3 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, reste, reste_sous_u, sup_bas, trapeze |
| overnight/m_1e100_0.49_hat_free.json | nuit/m_1e100_0.49_hat_libre.json | 0def0bc28639cd7a80bff3f7e7855162cd319fd79be2116255ce490d7ac87d0f | 7b506282a6e039016701368fae1ede0e424856d78a930bc1b4bbf97c3fb944ae | 668874dea27ba16b9e6e9f0bae5f2e7b1e9e02f649cd053a0781e18ac016150d | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, forme, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/m_1e20_0.49_hat_free.json | nuit/m_1e20_0.49_hat_libre.json | d224481e31667e1c75e7c2a04ab607718f4cd4c58ac607bc250b5b2fd170f0ff | 8b486f784d6519e5196460e83c9d2b83aac162fc03e9f825cce0d04ba9e0d9c9 | 934b28e243633d48f546722a3144ffba17953661d779933289e50cd37d5c0507 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, forme, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/m_H_0.49_hat_free.json | nuit/m_H_0.49_hat_libre.json | 8eae5b506f2328645f1c43758c75ba804d9af37e26c8923c884b6b6f4062e9b5 | f319c26789abc724683d8e7b2bb81fbb73d957561c80e4a26e6400063c2fc3d8 | 08f8f6ca77257ff963faf65410311ebd3dc0675d50edf1c105c442ab1caa1fb5 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, forme, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/sums_gw_a0.2.json | nuit/sommes_gw_a0.2.json | b188a080ccaaa96722e62fdb807e0c43a2bae160b9d4088a152c705d5b46e0be | ab0e949367e3dc1af61444a8054a9cb55f6c96437b61b222e0052680679a929f | c950afa1e0826bad395d8fee6ae64fade7a25d8cc9892b0ef28d5810231095ae | ancre, duree_sommes, ecart_sup, reste, reste_sous_u, sup_bas, sup_sous_u |
| overnight/sums_gw_a0.3.json | nuit/sommes_gw_a0.3.json | dafeef2ad62556db66d120ffd8e902c22f9e81325942c60aca37aa0e9b58cf6d | d46dd3952752bd72ce6310ca775e297c7871c969cb7ae055e63796392a454182 | aecd9aa92c00eb4dab43674d9b6434e2e369eb5824f5500a11febb586daa6d30 | ancre, duree_sommes, ecart_sup, reste, reste_sous_u, sup_bas, sup_sous_u |
| overnight/sums_gw_a0.4.json | nuit/sommes_gw_a0.4.json | 720c065b4317b826cc52c6710cb73685358f48c9617386026aee49a209b72060 | d70ef7044c3457e6d33f822bd0e6c0fcf24fffd5d4f4df3e53afe65c9f0aeb10 | 268ac8d39670540078021052205337e671c0f518f8e5e4ae4b76c54989a8ecce | ancre, duree_sommes, ecart_sup, reste, reste_sous_u, sup_bas, sup_sous_u |
| overnight/sums_gw_a0.49.json | nuit/sommes_gw_a0.49.json | e31fe76183dc1cca66f1a3812db76ea542bcc3c8cf23ec905ce311ed98f73cff | 3db45ac049aeccf82de42326681663e6c821671307d1b70f793a8e66bade0bc8 | efa79de63a07ecfb67d7edc4f76510acc9a83c5393c2fcb0e442681c62043457 | ancre, duree_sommes, ecart_sup, reste, reste_sous_u, sup_bas, sup_sous_u |
| overnight/z1e15_hat.json | nuit/z1e15_hat.json | ed631afaa96df50d11eaa0d984321aed01edd95f46e2211de048bc0702a9d121 | 768e2784afcb594af94e816087f04243552725f2c6d73a857769c9841014af67 | 07a5a287a248744a5d97675a0774c3d88618e3663eb5b1142cd9d5328d4c50e0 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/z1e15_phi.json | nuit/z1e15_phi.json | f8daa07666f56e605f0b4c6fa157ad743cc0b30a89c4e8350f3879f7abe54547 | 1e1f2b39a22b5c21495d011029025e29708a0809cb4de0176e2a632ecc5831b3 | cc27b6203eaaea5208c412762bd9322359410c543ef5e70f306de4630156de7c | Q_tete, au_bord_S_sqrt2, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, nom, pente_cout, pente_gain, pente_ok, poids, queue, regle_tenue |
| overnight/z1e20_hat.json | nuit/z1e20_hat.json | 1babf2176ff8fa1a80723bde836329419c0b10ac57f9d996447f8a40d0db74ee | c860226cd1a1e52cf2904d27997719320ef667bab77749f7b217d9dec2c3b7db | d58fb2b95aef2e3caaf0c400755b076494dc8ffc7c0ad2691cd0ea290192dd89 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/z1e20_phi.json | nuit/z1e20_phi.json | 3b6a750d66ae075ed9e87d3fb4b755d8a33c8bddc29aee8a7b1e0ad3410f2d5a | a161e09299e7ac81a9f626a70937c08eb508e0c51e9fda336e5e007b9937c7e8 | 6471160c957e32ce18a9baaed499156423db3ec1f8d183baeaf3309d9d75148f | Q_tete, au_bord_S_sqrt2, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, nom, pente_cout, pente_gain, pente_ok, poids, queue, regle_tenue |
| overnight/z1e30_hat.json | nuit/z1e30_hat.json | e5552a5f6f08637852fda585c08746a6c087023daeb736911fd52c4ae3a2a219 | 6afa7ecd4657b462df2cf95c8b9c0e8ba41952510e138627c1a401ecfeae4020 | d95309afa5ac04d37061d75b1f5acb1ae8e9ce280a302b1986b1c49e107f6ea3 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/z1e30_phi.json | nuit/z1e30_phi.json | 275c45e4e31eb81cf085a5c84b14a7ea69d37cfcfb934a2c2d68cb7c4b5e32eb | bf94dc33756316acbdee4b1bfedb6728506fa1f3a57a83af79384dc4b4e2c80f | bf94dc33756316acbdee4b1bfedb6728506fa1f3a57a83af79384dc4b4e2c80f | Q_tete, au_bord_S_sqrt2, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, nom, pente_cout, pente_gain, pente_ok, poids, queue, regle_tenue |
| overnight/z1e50_hat.json | nuit/z1e50_hat.json | eb4671a043da5badb9fdf5dc53a61f7c4ea3b8f6aa2292c4dd76ebbb72420a96 | c54cdbe0867f2e7c740bbba3a733af8fbcab7a9b44c0c293560dd3bbf6a35db4 | 4e65a49e1ddf920e143e5a79ab31f4a552afcff0b5ee745d5f8c8331a3ea2953 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/z1e50_phi.json | nuit/z1e50_phi.json | f04864705a7f61e177351ef1e50989b3685b2a3467fc0d91be3999e39051a6f7 | 9e1beb7250eabb6810eb3b5a56fa6828827318f50aa60f2248622c11ed0208d1 | add9bd023f0faf570c8bf9bb75ae1e6db3d0d79c56ac6af6c22dc1a330070e9d | Q_tete, au_bord_S_sqrt2, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, nom, pente_cout, pente_gain, pente_ok, poids, queue, regle_tenue |
| overnight/zH_a0.49_hat.json | nuit/zH_a0.49_hat.json | 064235a64866b8c6aac0db33aea36c264569b725b358389bc7c10ed200cd1fad | 7da709ae0943ed78c65d568f092b72970b36c6a6c2f24767a388c117831baa45 | 5304ff63b43e76eb1c81da66661225380f5abcd02950ba8617fac3cf104c5e50 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| overnight/zH_a0.4_hat.json | nuit/zH_a0.4_hat.json | 00d08603f1319a38a8895b0450f95fa68f89bd5c6d7961ac40e849fcd2464f6a | 7b53901dab717e4eecf7e080fb2177e23fea814b08cc90433094c5e96ff6f677 | ef177b119f248407c4dbc597a572e19973577d4a7591c26c5470eb93a032df28 | Q_tete, au_bord_S_sqrt2, cellules, cond_lobe, cran_dessous_negatif, densite, duree, g_brut, lignes, marge, marge_cran_dessous, milieu, nom, pente_cout, pente_gain, pente_ok, pic, pic_d, pic_y, poids, queue, regle_tenue, repli, trapeze |
| t3/cert_0.40625_100000000_U.json | t3/cert_0.40625_100000000_U.json | 0520bcae614a0ac86700c7276546c83141757f454eccfd58257555165fbe3406 | 84fc8643c37ec8ece07442e58f70c9848210fc44bdc9657915d8f09bb9cf0806 | 84fc8643c37ec8ece07442e58f70c9848210fc44bdc9657915d8f09bb9cf0806 | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.41015625_100000000_U.json | t3/cert_0.41015625_100000000_U.json | e008905321a978f97fe647c917fb4848d0b820fd0caffc0195637010fe5a5c65 | 4124165b69c94e4898a252148c12518b39071dfbfb5b9b1df63ed628069c4a5a | 4124165b69c94e4898a252148c12518b39071dfbfb5b9b1df63ed628069c4a5a | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.43359375_10000000_U.json | t3/cert_0.43359375_10000000_U.json | 007a7ae5096f1adce391ce970ecbd70b712e728f3aaf1cf4cb9890d441f64c2f | 00c73a0fd6a7e34c8fd99dffd3a1d376875fbe53bc33abecc9ac33f0fa47bafd | 00c73a0fd6a7e34c8fd99dffd3a1d376875fbe53bc33abecc9ac33f0fa47bafd | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.4375_10000000_U.json | t3/cert_0.4375_10000000_U.json | 539c5c0defde253ff7e471b1c84e69ee993fea16bed6b87c6c9412a298d6ef81 | 29f46738e7d5626d174a00c17f2ffa3cb10d4113ac4dc5d3fc798dc08aa8bd4c | 29f46738e7d5626d174a00c17f2ffa3cb10d4113ac4dc5d3fc798dc08aa8bd4c | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.46875_1000000_U.json | t3/cert_0.46875_1000000_U.json | 9e0b89117817c350989a9d09f2f5cf13a2fe9deef90044b9ca75c334d43e878e | 7b2099d49a4dceb2cb724c9f4d67bb51388b89f89ac8cdd2d99a5149c9b2d049 | 7b2099d49a4dceb2cb724c9f4d67bb51388b89f89ac8cdd2d99a5149c9b2d049 | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.47265625_1000000_U.json | t3/cert_0.47265625_1000000_U.json | ebacc28a0b44a39fd153810215e2e6ba920cf7e0f5b0d00c3d310158fa3d5f78 | 2bcfe6aaccf5cb74a49c52c54cb3d7d4f3f85d3093e46d337a8079b7208a3472 | 2bcfe6aaccf5cb74a49c52c54cb3d7d4f3f85d3093e46d337a8079b7208a3472 | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.515625_100000_U.json | t3/cert_0.515625_100000_U.json | 7319bb01998e73d7a7f58d16717dde885dd4dd318f6de3b47b7afeebb5789c2e | e8264d368ecf476758a8f6d07b5a40e402a048b926553135684c4a97af62fc60 | e8264d368ecf476758a8f6d07b5a40e402a048b926553135684c4a97af62fc60 | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.51953125_100000_U.json | t3/cert_0.51953125_100000_U.json | 52ca21c4438364bc20b7d2fa1d6dbdc90ea12e85811cfa716563874c6438c736 | 2f4b52b237054bfd09e9eae0312fc031a46fc77c6e2f27e8a1364b61e6ad92d3 | 2f4b52b237054bfd09e9eae0312fc031a46fc77c6e2f27e8a1364b61e6ad92d3 | croises_max, fenetres, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/cert_0.5_10000000_R1.json | t3/cert_0.5_10000000_R1.json | 2e567958d60be14457ec6cbb984f6b01f85f73223f9b6b412d954d7ddadfb1a4 | 4b2985bb4315feb6ddff6f57f219cb46f25312b2e9757b796197f2c2708b7651 | 4b2985bb4315feb6ddff6f57f219cb46f25312b2e9757b796197f2c2708b7651 | croises_max, delta_min_detecte, faux_zero, fenetre, fenetres, negatif_certifie, passe, plus_faible, queue, rayon_max, roues, secondes, de, a (window bounds) |
| t3/n1_0.328125_10000000.json | t3/n1_0.328125_10000000.json | 73b058137374327d97fd11a9baf548b7b1af701e0479ae9282caa83add998948 | a531d03f2570c3a94cbd5dbcc935e4982d929a2444bb4b5198c3e4ca73f19ece | a531d03f2570c3a94cbd5dbcc935e4982d929a2444bb4b5198c3e4ca73f19ece | aboutit, arches_positives_seules, secondes |
| t3/n1_0.34375_10000000.json | t3/n1_0.34375_10000000.json | 1aa0564e84fa7cfecc1c518319ec292a3d3bea4e105734c74d8f36f45ffd399e | 24e4886ffeb24107dfd8a69f2c3446ee1f967296f6c3973d57943677031c7213 | 24e4886ffeb24107dfd8a69f2c3446ee1f967296f6c3973d57943677031c7213 | aboutit, arches_positives_seules, fenetres, plus_longue, roues, secondes, une_roue |
| t3/n1_0.34765625_100000000.json | t3/n1_0.34765625_100000000.json | b6c4a96fc20045097ae2e072daef84d54456eabee608d1b913de2852e8519bf3 | c786027530c223aa54e8d930799725a2253e7bcfd860357e3ca5503d72c241bc | c786027530c223aa54e8d930799725a2253e7bcfd860357e3ca5503d72c241bc | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.359375_1000000.json | t3/n1_0.359375_1000000.json | fe2e14e591404173ced0c0bded5a74df8a15bace5ffdc8caf1107114551262e5 | dd887eedf571192d92d8dd5e43e65fb42a499d51a63948ab022914459f433b29 | dd887eedf571192d92d8dd5e43e65fb42a499d51a63948ab022914459f433b29 | aboutit, arches_positives_seules, secondes |
| t3/n1_0.37109375_10000000.json | t3/n1_0.37109375_10000000.json | be8db523a51a2dd534393b5e86159b2174b5d9be9881294a1310dabbf49c56be | af737b7200ce4052fd3311a9c267430ef56cd4d04091e9a5424d674b4d894135 | af737b7200ce4052fd3311a9c267430ef56cd4d04091e9a5424d674b4d894135 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.375_1000000.json | t3/n1_0.375_1000000.json | 5f42e4a9222b56e8de510ca018382dd036a5d95052d1d348aab43e95fc25e0d1 | 5b02a251613476796e2d09c3ab46adb8a9d42e8a51f9ea2ff4343fe452c207e9 | 5b02a251613476796e2d09c3ab46adb8a9d42e8a51f9ea2ff4343fe452c207e9 | aboutit, arches_positives_seules, fenetres, plus_longue, roues, secondes, une_roue |
| t3/n1_0.375_100000000.json | t3/n1_0.375_100000000.json | 3a00cb955abd85d11308caa8d0b68deb314eb9c7b4693a36ca374391cbb06d9b | 9f0e121829ebfd0c8097d7e4aeaf32c3ba423804b955914588b412126f956a63 | 9f0e121829ebfd0c8097d7e4aeaf32c3ba423804b955914588b412126f956a63 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.37890625_100000000.json | t3/n1_0.37890625_100000000.json | b21d9ea03549bf05104b0f04ef15a2fa8893f6c4eec6f99826174c5752e12935 | 1e0916ee992fa35fa1a38f6af94896ed9bed358a80dccaf8a34f3db3bbeeb218 | 1e0916ee992fa35fa1a38f6af94896ed9bed358a80dccaf8a34f3db3bbeeb218 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.39453125_10000000.json | t3/n1_0.39453125_10000000.json | f3df0bfb33b5ad1f0834427c4dffa01cb5b2ce280917390555995339f6db14bd | 8602c05c906fb3e5b7337f290f5f0a3733bc4ff8de416d4e076c57e769d3d414 | 8602c05c906fb3e5b7337f290f5f0a3733bc4ff8de416d4e076c57e769d3d414 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.40234375_1000000.json | t3/n1_0.40234375_1000000.json | 4e8b7d33fd9ab8b103ac849074ace44bd416b0cf1fb5672e58a81fb12b6c008f | 39b967e1d687e1634965a2b2c446d1b93e2b512fb78fa9b2ef01d0423d9b95c0 | 39b967e1d687e1634965a2b2c446d1b93e2b512fb78fa9b2ef01d0423d9b95c0 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.40625_10000000.json | t3/n1_0.40625_10000000.json | 44f18329e8cb26d4929d18f1ab1dbea19fa5757a530d2046d066b42fe6f9d2a7 | 17356b9e35997d11cead364bd26da9fc9274963e32b4c4b66651cc6ed7d8022b | 17356b9e35997d11cead364bd26da9fc9274963e32b4c4b66651cc6ed7d8022b | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.42578125_1000000.json | t3/n1_0.42578125_1000000.json | 5892fd4e24da7c53e84962bddd425a7ea76c3ec499116b588d5caa8311308246 | fee336088cbfe7b21febb37c5838cf59818eefd318b8d97feb02d23befe40a18 | fee336088cbfe7b21febb37c5838cf59818eefd318b8d97feb02d23befe40a18 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.4375_1000000.json | t3/n1_0.4375_1000000.json | 9850ff1363ae03081d0e047e8c43daf5f4c9d2d08cfb80ba4219bb4e42a1f84a | d0192c342da8ff445f7e441d8e6a51ac80174d6a13e8dd6a2e5194c1195e6870 | d0192c342da8ff445f7e441d8e6a51ac80174d6a13e8dd6a2e5194c1195e6870 | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |
| t3/n1_0.5_10000000.json | t3/n1_0.5_10000000.json | 9907946237bec089f9edb8eb01ae9b021981bfafafee0c7714d9fca99309e644 | 84f4ee933060d469f6d603717a622ef6363b696dc3c1756ac0c34d3f8368828f | 84f4ee933060d469f6d603717a622ef6363b696dc3c1756ac0c34d3f8368828f | aboutit, arches_positives_seules, croise, croises, echecs_avant, fenetres, plus_longue, premiere, rayon, roues, secondes, une_roue, de, a (window bounds) |

Scripts that write these fields: recertify_window.py (cert_laws_*.json), cert_weights.py (cert_weights_*.json), lib_overnight.py
(overnight/gw_*.json, sums_*.json, z*.json), t4/cert_main.py with t4/lib_overnight.py (overnight/m_*_free.json), t3/b_cert.py
(t3/cert_*.json), t3/n1_r3.py (t3/n1_*.json); chain_budget.py reads tour_phases_E.json. tour_phases_E.json was written by
window_tour_mp.py, whose own field names were already English; `stop` and `replay` were added to the stored chain afterwards.

## Scripts by role

**Phases and shared pieces.**
- [`phases.py`](tour/phases.py): Step 1: the prime powers n <= X, Lambda(n), log n and the phase H*log n mod 2pi, computed in balls (Arb, 128 bits).
- [`phases_seg.py`](tour/phases_seg.py): Phases in balls by slices [A, A + B): segmented sieve, prime powers, Lambda(n), log n, H*log n mod 2pi (Arb).
- [`window_shared.py`](window/window_shared.py): Shared pieces of the window computations: prime powers, phases at a height (cached in cache/), double-precision pilot of g_w.
- [`common_tour.py`](tour/common_tour.py): Computes the shared tour bounds from H, L, the phase file at X and the stated error bound for NumPy’s trigonometric and exponential functions.
- [`lib_overnight.py`](window/lib_overnight.py): Overnight certificates, in balls: second-order envelope of the exact weight, laws for every number that was still posed.

**Tours of the window theorem.** Run the commands in this group from `tour/`.
- [`window_tour.py`](tour/window_tour.py): One tour of the window theorem, with no posited step and no assumption on the libm: python3 window_tour.py PHASES H L theta_mode S_top [S_start]
- [`window_tour_mp.py`](tour/window_tour_mp.py): One tour of the window theorem, with no posited step and no assumption on the libm: python3 window_tour_mp.py PHASES H L theta_mode S_top [S_start]
- [`chain_budget.py`](tour/chain_budget.py): A posteriori check of the stored chain (tour_phases_E.json), replayed with the corrected window_tour_mp.py.
- [`s0_tour.py`](tour/s0_tour.py): S_0(H) inferred, with no posited constant: python3 s0_tour.py PHASES H mu theta_mode
- [`fixpoint.py`](tour/fixpoint.py): mu and S_W inferred together, with no posited constant: python3 fixpoint.py PHASES H theta_mode
- [`s0_lower.py`](tour/s0_lower.py): Certifies a lower bound for S_0(H + L) by enclosing the bracket of Theorem W at a dyadic point and checking its sign.

**Certificates in balls.**
- [`cert_laws.py`](window/cert_laws.py): g_w in balls by the stated laws (see the comments). Mean of the two centres, x1 in [H, H + L].
- [`cert_weights.py`](window/cert_weights.py): g_w and g0 with the exact-weight envelope, in balls. Keeps the Phi certificates untouched.
- [`recertify_window.py`](window/recertify_window.py): Final certificates in balls, fine bracket and old bracket.
- [`sw_arb.py`](sw_arb.py): S_W and mu* re-certified entirely in balls, with no float in the decision: python3 sw_arb.py
- [`n3_vars.py`](n3_vars.py): Overnight, point 3 and the smallest Taylor degrees of rtrig. In balls, with no number posited outside a declaration.
- [`r_lean.py`](r_lean.py): Independent re-check of hmus and hG1, from the Lean definitions

**Double-precision pilots (they decide nothing).**
- [`opt_g0.py`](window/opt_g0.py): For g0 on x1 >= H: minimum of g with the absolute sum B-tilde, pattern search with dyadic steps. Double precision pilot; decides nothing.
- [`opt_laws.py`](window/opt_laws.py): Minimum of g on (S, t) for a = 0, by pattern search with dyadic steps. Double precision pilot; decides nothing.
- [`opt_weights.py`](window/opt_weights.py): Descent on (S, t) with the exact-weight envelope, a = 0. Double precision pilot; decides nothing.
- [`weights_test.py`](window/weights_test.py): Tests B to G of the exact-weight lemma, double precision; no certificate. Writes weights_test.json.

## Layout

- [`window/`](window/): the certification of the window (laws, weights, overnight runs)
- [`tour/`](tour/): the tour: phases, S0, fixed point, chain
- [`data/`](data/): zeros.npz
- [`t3/`](t3/): the third pass
- [`t4/`](t4/): the fourth pass
- [`overnight/`](overnight/): the outputs of the overnight runs
