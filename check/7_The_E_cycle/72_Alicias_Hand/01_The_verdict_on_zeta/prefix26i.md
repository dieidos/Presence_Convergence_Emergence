# The first visits of the 26i calendar

The visit code $s$ and the precision step $m$ are two distinct integers. The active file defines `requestAt s` by decoding at once the rational centres, their rational coefficients and the step. A visit may designate no request. The attached Lean check uses the same decoder, verifies this equality by reduction and prints the 32 results for $0 ≤ s < 32$. [Active file](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_06_ClosedVerdict.lean) · [Lean check](lean/Prefix26i.lean) · [Full output](results/prefix26i_output.txt)

| Visit code | Decoded request and step |
|---|---|
| 0, 1, 4, 9, 16, 25 | Empty request, with m = 0, 1, 2, 3, 4, 5 respectively |
| 2–3, 5–8, 10–15, 17–24, 26–31 | `none` at each of these 26 codes |
| 1302408906694924819487312308 | Centre 0, coefficient +1, m = 2 |
| 3216389776353381805189295008126412611678458956303081774 | Centres 0 and 1, coefficients +1 and −1, m = 2 |

The empty request has a smoothed density exactly zero. The theorem `zeroC_stays_undecided` therefore gives Undecided at the six steps visited, for any positive width. At the 26 codes without a request, no verdict is defined by this visit. On the two probes at m = 2, the attached computation stops at decoding.

The same check encodes the request with centres 14 and 21, coefficients +1 and −1, at step 73 of the calendar. It then decodes it and recovers the four data. At S = 2, the independent Arb receipt gives $Q-2r_{73}>0.0114261$, which implies Positive by the theorem on external bounds. The output contains the 209-digit integer code. [Numerical receipt](results/result.json) · [Computation and its two checks](README.md)

From the `proof/` project, already compiled, `lake env lean` on [Prefix26i.lean](lean/Prefix26i.lean) reads the prefix.

## What the engine does with the calendar

The engine runs this calendar: it reads each code with the same decoder, writes one line per visit, orders the requests notch by notch and stops on a request when the proofs suffice; it resumes a run where it left off, byte for byte, and refuses a journal that has been altered. The proofs below say what each of its verdicts is worth; they do not depend on its runs.

The Lean calendar uses the 26i decoder, and the equality by reduction covers every natural number. [Lean decoder](../../../9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/RequestCalendar.lean) · [Formal link](lean/CalendarAgreement.lean) · [Inputs in 26i](lean/TraversalWitnesses.lean)

| Decoded input | What the calendar does |
|---|---|
| No request | No test to judge. |
| Empty family at the requested precision step | Undecided: its smoothed density is exactly zero and `zeroC_stays_undecided` applies for any positive width. |
| Non-empty family at the requested precision step | The full request is kept for a later computation. |

The calendar code designates a Weil test and its precision. A hosting verification rectangle designates an occurrence of ζ and, where applicable, its copy. [Computation for an imposed occurrence](../../../9_Conclusion/90_Theorem_of_Topimatics/02_The_converse/README.md)

## Verdict of a non-empty request that cancels

When the same centre appears twice with opposite rational coefficients, the combination vanishes identically. The Lean proof covers every positive width and every step as soon as, at each centre of the family, the sum of the incoming coefficients is zero: its smoothed density is zero and the theorem `zeroC_stays_undecided` applies. If the sum is not zero, the same concrete certificate fails in Lean. [General proof and step 3 instance](lean/ZeroVerdictAgreement.lean)

## Judging at the requested step

A verdict at step $m$ rests on rational bounds of the centre and of the radius of the 26i ball. A centre with zero coefficient preserves the mass and the computed smoothed density; the radius grows with the sum of the absolute values of the distinct named centres. The proofs verified in Lean identify the classification when the enclosures contain the prescribed values; their numerical correctness rests on the Arb prover. [Proof for the named centre](lean/NamedCentreVerdict.lean) · [Link of the bounds](lean/VerdictAgreement.lean) · [Check of the sums at small steps](verdict_sums.md)

### Resuming a request at the same step

A fair traversal visits each request again at increasing levels of resources and delay. At stage \(s\), `Nat.unpair s = (j,v)` designates the Lean code \(\mathrm{start}+j\), and `Nat.unpair v = (t,b)` gives the delay level \(t\) and the level of arithmetic resources \(b\). The step \(m\), the centres and the coefficients come from decoding the same code at each attempt. A request already judged keeps its first verdict. [Proof of discovery of a finite receipt](../../../9_Conclusion/90_Theorem_of_Topimatics/04_Soundness/lean/FairSearch.lean)
