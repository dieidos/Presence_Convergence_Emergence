# Checking the verdict at the requested step

A request fixes a positive rational width \(S\), a finite family of rational centres and coefficients, and a precision \(m\). The 26i module compares the centre \(A=\mathrm{QCalc}\) and the radius \(B=\mathrm{closedQRadius}\) of the computation defined at this step. When \(\kappa_{m+8}\le0\), the result is Undecided. When the gate opens, \(A>B\) gives Positive, \(A<-B\) gives Negative and \(-B\le A\le B\) gives Undecided. The two equalities are included. The engine's verdicts are these comparisons, made on the rational bounds of enclosures computed by Arb. Lean proves that every verdict so certified is its own, under the hypothesis that these enclosures do contain the stated expressions. [Definition](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_06_ClosedVerdict.lean) · [Formal criterion of the enclosures](lean/VerdictAgreement.lean)

## How the computation reaches large steps

Set \(h=m+1\), \(N=m+8\), \(n=h^5\). The archimedean sum of Lean uses the left points \(r_k=c+S t_k\) with \(t_k=-h+2hk/n\), each with the weight \(2Sh/n\). For any partition of these indices into blocks, a bound valid on a whole block, multiplied by the exact number of its indices, encloses the sum of that block. The Gaussian factor is monotone in \(|t_k|\), and

\[
 \phi_m(r)=\log h-\sum_{j=0}^{m}
 \frac{j+1/4}{(j+1/4)^2+(r/2)^2}
\]

is even and increasing in \(|r|\). On a block, its two bounds are attained at the bounds of \(|r|\). By the digamma recurrence, the rational sum equals \(\Re\{\psi(z+h)-\psi(z)\}\), where \(z=1/4+ir/2\). On the omitted indices where \(|t_k|>T\), each product has modulus at most \(e^{-T^2}(5+2\log h)\). This estimate comes from \(\sum_{j<h}1/(j+1/4)\le5+\log h\). It is multiplied by the weight and by the number of omitted indices. [Left sum and archimedean radius](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_03_ArchBall.lean) · [Digamma recurrence, DLMF 5.5.2](https://dlmf.nist.gov/5.5.E2)

The prime contributions bear exactly on the powers \(p^j\le N\), with \(\Lambda(p^j)=\log p\). For a cut of the primes at \(X<N\), the modulus of the remaining slice is dominated by the positive tail of the project as soon as \(\kappa_X>0\). Otherwise, \(N\log N\) remains an elementary upper bound. For the radius at the target step, one uses \(\psi(X)\le\psi(N)\le\theta_N N\). The quadrature term of the radius, before division by \(2\pi\), simplifies exactly to \(40S/h+40S^2/h^3\). [Closed tail and radius](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_04_ClosedRadius.lean) · Engine (internal, not published)

## Two checks that distinguish the verdict from the sign of the smoothed density

At width 2, the request with centres 14 and 21 and coefficients \(+1,-1\) gives **Undecided at step 36 of the calendar** and **Positive at step 37**. Both verdicts are obtained by enclosing the prescribed sum at their own step. The value of \(Q(G)\) is the same during the two readings. A public script replays them from the definitions of the verdict, with the blocks of the previous section: at step 36 the centre \(A\approx1.980\) stays below the radius \(B\approx1.9929\), at step 37 \(A\approx1.981\) exceeds \(B\approx1.9404\). [Replay of the verdicts at steps 35 to 38](verdict_at_step.py) · [Output](results/verdict_at_step_output.txt)

At step 73 of the calendar, adding the centre 1000 with coefficient zero preserves \(G\), \(Q(G)\) and \(A\). The 26i radius, however, depends on the sum of the absolute values of **all the distinct named centres**. In this test, the verdict goes from **Positive** to **Undecided**. A Lean proof establishes the preservation of \(A\) and of the mass, as well as the exact growth of the radius, for any new centre of zero coefficient. A program that removes this centre before computing the radius can therefore return the wrong verdict. [Proof for any named centre](lean/NamedCentreVerdict.lean)

A second computation evaluates the Lean formulas literally at small steps, summing each rectangle, each term of \(\phi_m\) and the prime powers obtained by division. It recovers the verdicts of the grouped computation. The test includes a request where the resources of the computation must be increased at the same step to certify Undecided. This comparison is internal to the engine and is not published.

## Scope of the guarantee

For a given step, the formal sums are finite. By increasing the prime cut, the number of blocks and the precision of the balls enough, the enclosure can separate a strict gap at the threshold. The vanishing of all the aggregated coefficients is a case of equality that rational arithmetic closes exactly. For another equality \(A=\pm B\), ever finer balls may still overlap the threshold. The mathematical result is then Undecided. To attest it, the computation must produce a closed inclusion or an additional exact certificate. The project does not prove that this succeeds for every non-zero rational request. [Equality and boundary check](lean/VerdictAgreement.lean) · [Exact rational cancellation](lean/ZeroVerdictAgreement.lean)

The resources of the computation are the cut of the primes actually computed, the budget of quadrature blocks and the precision of the balls. Changing these resources tightens the receipt of the same request. The width, the step and all the named centres remain those of the requester.

### Two rational requests on either side of the boundary

At width 2 and at step 73 of the calendar for the terms (14,+1) and (21,−1), write A for the centre and B for the radius before the addition. For a fresh positive centre x of zero coefficient, the radius becomes B+Lx, with L = (2+2 exp(−49/16))/(74 √π). The quotient (A−B)/L therefore defines an exact real centre of equality. The Arb computation of `radius_boundary.py` encloses this quotient near 62.8546, strictly between the neighbour fractions of the next section, which checks its positivity and its distinctness from the two centres of the support. By the rule of that section, the two extensions at 62 and at 64 receive Positive and Undecided. The enclosure does not decide whether the quotient itself is rational. [Enclosure of the quotient](results/receipt_radius_boundary.json) · [Radius identity](lean/NamedCentreVerdict.lean)

### Building the exact threshold and answering for imposed rationals

The theorem *exact_boundary_from_strict* starts from a family of non-negative centres. If \(B<|A|\) and if the slope \(L\) is positive, the negative centre \(x_*=-(|A|-B)/L\) is added with zero coefficient. It is automatically distinct from all the starting centres. The formal computation preserves \(A\) and gives exactly \(B+L|x_*|=|A|\). Lean concludes **Undecided** at the initial step. In the witness above, the initial ball even gives \(Q(G)>0\). Thus the test stays non-zero right up to the boundary. The added term changes the presentation of the test on which the radius depends. This term has a real coordinate defined by an expression. The calendar asks for rational coordinates.

To handle a rational coordinate chosen by another Hand, the second computation encloses \(d_*=(A-B)/L\) separately between the fractions \(a/b=1572749/25022\) and \(c/d=1461182/23247\). It encloses the finite left sum of 26i by the integral, the error of the trapezoidal rule and the correction at the two endpoints. The program checks the two strict comparisons with Arb, as well as the integer identity \(bc-ad=1\). For any fraction \(u/v\) strictly between these neighbours, \(bu-av\) and \(cv-du\) are positive integers. The identity

\[
v=d(bu-av)+b(cv-du)
\]

gives \(v\ge b+d\). This lemma is verified in Lean. For this family, any additional negative centre whose reduced denominator is less than \(b+d\) is classified by integer multiplication. When \(|x|\le a/b\), one obtains Positive. When \(|x|\ge c/d\), one obtains Undecided. These two implications also apply to large denominators. The rationality of \(d_*\) remains open. [Computation of the neighbours](radius_boundary.py) · [Arithmetic receipt](results/receipt_radius_boundary.json) · [Construction and Farey lemma](lean/NamedCentreVerdict.lean)

Lean also receives the rational endpoints that the engine returns and re-verifies its comparisons, including a budget first insufficient then sufficient at the same step; the engine resumes its journal where it left off. Lean verifies the rational comparisons, and the guarantee on the verdict is conditional on the validity of the analytic enclosures produced by Arb.

The lemma *unused_centres_radius* extends the construction to any finite family of fresh centres of zero coefficient. The growth is exactly \(L\sum_x |x|\). If the added centres are rational, this sum is rational. For the starting family and the boundary built above, reaching equality by any number of such rational additions is therefore equivalent to the rationality of \(d_*\). The converse direction uses the single centre \(-d_*\). [Proof for a finite family](lean/NamedCentreVerdict.lean)

Another search can bear directly on the active coefficients. For two fixed distinct centres, and the imposed width and step, take the coefficients \(1,t\). On each half-line where the sign of \(t\) is fixed, \(A(t)\) and \(B(t)\) are quadratic in \(t\), with real coefficients given by the sums of the project. An identity factorising \(B(t)-A(t)\) or \(B(t)+A(t)\) and vanishing at a non-zero rational root would provide an exact receipt for this request. The computation would have to carry the identity and its hypotheses to the Hand that verifies. To certify only Undecided, two proofs of \(B(t)-A(t)\ge0\) and \(B(t)+A(t)\ge0\) suffice. The search for such a factorisation for a non-zero rational request remains open. [Formulas in the coefficients](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_05_Combination.lean)

