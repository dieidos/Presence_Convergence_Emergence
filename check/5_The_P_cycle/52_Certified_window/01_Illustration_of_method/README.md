# Translated certificates (cert385)

The two ball-arithmetic certificates of this folder were translated to English by a deterministic renaming of fields
and labels. No value was changed: every number is identical and in the same order. The fingerprint after translation is the one of the file as deposited (cert_rt385.json has CRLF line ends).

| File | SHA-256 before translation | SHA-256 after translation |
|---|---|---|
| cert_rt385.json | 1c822b45d7e61e73444dc0a7f8d9753b9858b0610b70df36317516992bfad525 | 52972fa68ab08bdc506afa70e61af6b199581f23c5465029edb599480640a77c |
| weil_blocks385.json | 1335c0dd57a9d9b9c56381f5f734d3c8f6daa636e0ce72e3132f06f3096931a7 | 2647a1b61cffdd2c34611ae96af8b374abbd20e3ff857b5afd8531e0f76b72f8 |

Fields renamed in cert_rt385.json: roues → wheels, fenetres → windows, fenetre → window, mu_prouve → mu_proved, rayon_max → max_radius, marge_globale_prouvee → proved_global_margin, hypothese → assumption, secondes → seconds.
Label of cert_rt385.json (`assumption`), translated from the French of the original file: "none on the libm: log in balls, exp and cos by rtrig (IEEE 754), cross blocks in balls".
Label of weil_blocks385.json (`rule`): "374 Gram midpoints of the windows [10+40w,40+40w] + the 11 midpoints outside the windows closest to a window, attached to it".

cert_rt2.py writes these English field names and labels.
