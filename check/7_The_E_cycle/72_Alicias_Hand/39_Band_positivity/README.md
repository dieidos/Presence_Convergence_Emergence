# T15_39 · Band positivity: the two numbers

The Lean theorem `BandFromPrimes.sqrtR_lt_golden_mul_S0W` (`T15_39_BandPositivity.lean`) proves √R_ζ(c) < ((3 − √5)/2)·S0W(c) for every c ≥ 5·10⁸, with R_ζ(c) = 1/log(c/2π). It names two numbers as hypotheses. This folder certifies both, in ball arithmetic (Arb through python-flint, 128 bits).

| Hypothesis | Statement | How |
|---|---|---|
| `S2BGoldenCert` | S²·B(S) > φ⁴/2 = (7 + 3√5)/4 for every S ∈ (0, 0.61499] | On (0, 0.43]: G(S) ≥ G(0.43) > 3.4869 > φ⁴/2, with G drawn from Nair's bound. On [0.43, 0.61499]: bisection, a²·B_N(b) > φ⁴/2, with N = 10⁷ |
| `S0At5e8Cert` | S0W(5·10⁸) ≤ 0.61499 | Φ(0.61499, 5·10⁸) > η, with Φ bounded below as in [`../38_Hand_from_primes/`](../38_Hand_from_primes/) |

Definitions, inputs and tail bound: [`../38_Hand_from_primes/s2b_lib.py`](../38_Hand_from_primes/s2b_lib.py) and its README. The only published input is Nair (1982).

```text
python -I -B -X utf8 cert.py   # -> results/cert.json, about one minute
```

The certificate is outside the Lean kernel: Lean keeps both statements as named hypotheses (`Prop`, never axioms). The value (3 − √5)/2 is imposed by the passage from the point to the circle (`passage_crossing`); reading it as the notch of the Hand is the author's reading.
