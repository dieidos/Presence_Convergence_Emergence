# Replay of the window chain: result

4 November 2026. Criterion: `criterion.md`. Output: `tour/tour_phases_E.json`. Duration: about 3.4 h on 6 cores.

**Outcome: Theorem 5.2.c confirmed, same widths and same S\* = 0.3122344123014287. Outcome 1 is, however, not met to the letter on the last row.**

| Check | Result |
|---|---|
| Widths | 38 out of 38, identical to the reference |
| S ≤ 0.312235 reached | yes, no failure |
| Smallest certified margin | +0.0030840, at S\* |
| Smallest link | +0.000200 |
| Deviation of margins and links, rows 1 to 37 | ≤ 1.43·10⁻¹², below the threshold 10⁻⁹ |
| Row 38, S\* | **margin 0.0031 against 0.7550; 1,104 points against 1,301** |

## The deviation on the last row

The criterion required a deviation below 10⁻⁹ on **every** margin: row 38 does not meet it, and this is recorded as such.

**Explanation.** The margin of a row depends on the refinement already done. In the reference, the last width had been refined while looking for a next step, hence 1,301 points and a margin of 0.755. The replay stops at S ≤ 0.312235 (`STOP_AT`) and refines S\* only up to a positive margin, hence 1,104 points. The pointwise margin agrees with this shift (1.1653 against 1.1652), and a positive margin is all that the statement requires at S\*. The refinement of the reference was not recomputed to check this.

The criterion should have provided for this case. It was not modified.

## Limit

That of the criterion: sums, cos, sin and exp stay in double precision, with the IEEE 754 bounds of the script. The NumPy operations in the container of the 4 November run were not verified, including the absence of FMA contraction; the status "Certified" of Theorem 5.2.c rests on this condition. check.py does not replay the chain (step chain_budget checks the stored chain a posteriori); step rtrig checks, on the replay machine, that the elementwise a*b+c of NumPy rounds twice. Nothing about RH beyond [H, H + 10].
