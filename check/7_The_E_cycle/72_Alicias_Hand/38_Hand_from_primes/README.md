# T15_38 · Hand from primes: the two numbers

The Lean theorem `HandFromPrimes.delta_n_gt_half` (`T15_38_HandFromPrimes.lean`) proves δ_n(c) > ½ for every c ≥ 10³. It names two numbers as hypotheses. This folder certifies both, in ball arithmetic (Arb through python-flint, 128 bits).

| Hypothesis | Statement | How |
|---|---|---|
| `S2BCert` | S²·B(S) > 2 for every S ∈ (0, 29/10] | On (0, 1/2]: G(S) ≥ G(1/2) > 2.5586 > 2, with G the lower bound of S²B drawn from Nair's bound. On [1/2, 29/10]: on each [a, b] of a bisection, a²·B_N(b) > 2, with B_N the sum over prime powers up to N = 10⁶ (a lower bound of B, decreasing in S) |
| `S0At1000Cert` | S0W(10³) ≤ 21/20 | Φ(21/20, 10³) > η_{10³}, with Φ bounded below: aPsi ≤ 9/2 (`aPsi_le`), and B ≤ B_N + a closed-form tail (Λ(n) ≤ log n). Φ(·, c) is strictly increasing on [1/log c, 6] (`Phi_strictMonoOn_inv_log`) |

The definitions are those of the Lean files, word for word (see the docstring of `s2b_lib.py`). Assumed: neither the Riemann hypothesis, nor the prime number theorem, nor any zero. The only published input is M. Nair, *On Chebyshev-Type Inequalities for Primes*, Amer. Math. Monthly 89 (1982), no. 2, 126–129, doi:10.1080/00029890.1982.11995398: lcm(1, …, n) ≥ 2ⁿ for n ≥ 7, hence ψ(x) ≥ (x − 1) log 2 for x ≥ 7.

S0W(10³) ≤ 1.05 is also certified, under the same name, by [`zone_cert.json`](../../../5_The_P_cycle/51_Barrier_for_upper_bounds/06_Proposition_5_1_a/zone_cert.json) (certified upper end 1.0492835212498903), with the fixed value aψ = γ + π/2 + 3 log 2 in place of the Lean bound aPsi ≤ 9/2. For fixed width and centre, changing this constant changes the value of Φ by (9/2 − aψ)·erfc(6) < 10⁻¹⁷, far below the margin. That file corroborates this one.

```text
python -I -B -X utf8 cert.py   # -> results/cert.json, about 15 seconds
```

The certificate is outside the Lean kernel: Lean keeps both statements as named hypotheses (`Prop`, never axioms).
