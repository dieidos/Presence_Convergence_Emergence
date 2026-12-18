# tour

The tour of the window: the phases, the lower bound of S0, the fixed point and the chain (steps phases, s0_lower, fixpoint, chain_budget).

- [`chain_budget.py`](chain_budget.py): A posteriori check of the stored chain (tour_phases_E.json), replayed with the corrected window_tour_mp.py.
- [`common_tour.py`](common_tour.py): Computes the shared tour bounds from H, L, the phase file at X and the stated error bound for NumPy’s trigonometric and exponential functions.
- [`fixpoint.py`](fixpoint.py): mu and S_W inferred together, with no posited constant: python3 fixpoint.py PHASES H theta_mode
- [`phases.py`](phases.py): Step 1: the prime powers n <= X, Lambda(n), log n and the phase H*log n mod 2pi, computed in balls (Arb, 128 bits).
- [`phases_seg.py`](phases_seg.py): Phases in balls by slices [A, A + B): segmented sieve, prime powers, Lambda(n), log n, H*log n mod 2pi (Arb).
- [`s0_lower.py`](s0_lower.py): Certifies a lower bound for S_0(H + L) by enclosing the bracket of Theorem W at a dyadic point and checking its sign.
- [`s0_tour.py`](s0_tour.py): S_0(H) inferred, with no posited constant: python3 s0_tour.py PHASES H mu theta_mode
- [`tour_phases_E.json`](tour_phases_E.json): the stored chain of one tour of the window: its question (H, L, S_top), the phase file it used, every link of the chain, its worst link and where it stops; read back by `chain_budget.py`.
- [`window_tour.py`](window_tour.py): One tour of the window theorem, with no posited step and no assumption on the libm: python3 window_tour.py PHASES H L theta_mode S_top [S_start]
- [`window_tour_mp.py`](window_tour_mp.py): One tour of the window theorem, with no posited step and no assumption on the libm: python3 window_tour_mp.py PHASES H L theta_mode S_top [S_start]
