# window

The certification of the window: the laws, the weights and the overnight runs (steps main_*, weights_*, overnight_*, weights_test).

- [`cert_laws.py`](cert_laws.py): g_w in balls by the stated laws (see the comments). Mean of the two centres, x1 in [H, H + L].
- [`cert_laws_g0.json`](cert_laws_g0.json): g0 = 1.4195014 (rounded up) on x1 >= H, at Phi (recertify_window.py zero g0)
- [`cert_laws_gw_close.json`](cert_laws_gw_close.json): g_w = 1.0210812 on the window, at Phi (recertify_window.py w gw_close, k = 2, J = 88)
- [`cert_weights.py`](cert_weights.py): g_w and g0 with the exact-weight envelope, in balls. Keeps the Phi certificates untouched.
- [`cert_weights_g0.json`](cert_weights_g0.json): g at the exact weight, x1 >= H: 1.2954810 (cert_weights.py z g0, cells 2^-12, 2^-14)
- [`lib_overnight.py`](lib_overnight.py): Overnight certificates, in balls: second-order envelope of the exact weight, laws for every number that was still posed.
- [`opt_g0.py`](opt_g0.py): For g0 on x1 >= H: minimum of g with the absolute sum B-tilde, pattern search with dyadic steps. Double precision pilot; decides nothing.
- [`opt_laws.py`](opt_laws.py): Minimum of g on (S, t) for a = 0, by pattern search with dyadic steps. Double precision pilot; decides nothing.
- [`opt_weights.py`](opt_weights.py): Descent on (S, t) with the exact-weight envelope, a = 0. Double precision pilot; decides nothing.
- [`recertify_window.py`](recertify_window.py): Final certificates in balls, fine bracket and old bracket.
- [`weights_test.py`](weights_test.py): Tests B to G of the exact-weight lemma, double precision; no certificate. Writes weights_test.json.
- [`window_shared.py`](window_shared.py): Shared pieces of the window computations: prime powers, phases at a height (cached in cache/), double-precision pilot of g_w.
