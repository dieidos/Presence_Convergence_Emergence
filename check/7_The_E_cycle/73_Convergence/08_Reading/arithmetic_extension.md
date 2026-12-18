# Arithmetic extension and filling of a Weil realisation

## Result and limits

We establish (A) a sufficient criterion, computable on the side of the prime numbers, for extending a realisation without modifying the old one, and (B) the existence of an extension by a wheel far enough away, for every finite family of wheels that is already strictly positive. Result B guarantees neither a close extension, nor a dense family of tests, nor RH. The algebra is that of the Schur complement and of the extension of a Gram matrix; no bibliographic priority is claimed.

The intuition kept is: an intrinsic datum stays fixed; one reads its realisation defect; one enlarges the ambient space to realise the missing interactions. The zeros of zeta are neither moved nor removed.

## 1. Datum, candidate and defect

Take real, even test functions, admissible in the explicit formula of the article. Their Weil form, after adding m new tests, is

\[
W_+=\begin{pmatrix}A&B\\B^T&D\end{pmatrix},\qquad A\succeq aI>0.
\]

All the entries are those of the explicit formula, with no interaction removed. Assume given an old realisation \(F^TF=A\), where the columns of F represent the old tests in a Euclidean space.

Choose a real matrix C of size n×m, computable (for instance dyadic), which proposes to represent the new tests by FC. Set

\[
E=B-AC,\qquad K=D-B^TC-C^TB+C^TAC.
\]

E is the defect of the interactions with the old realisation. K is the residual form after this change of coordinates. These objects are defined without assuming W_+ positive.

## 2. Lemma A: extension test with certified correction

Assume that certified bounds give

\[
\|E\|_2\le\eta,\qquad K\succeq\kappa I,
\qquad s:=\kappa-\eta^2/a>0.
\tag{A}
\]

Then W_+ is strictly positive and admits a realisation extending F, with at most m new dimensions. More precisely,

\[
H=C+A^{-1}E=A^{-1}B,\qquad
S=D-B^TA^{-1}B=K-E^TA^{-1}E\succeq sI.
\]

Choose \(R^TR=S\). The extension is

\[
\boxed{F_+=\begin{pmatrix}F&FH\\0&R\end{pmatrix},
\qquad F_+^TF_+=W_+.}
\tag{F}
\]

**Proof.** Since A^{-1}⪯a^{-1}I, E^TA^{-1}E⪯η²/a I. The identity for S is checked by expanding E=B−AC. Hence S⪰sI. The old scalar products remain A; the cross products equal AH=B; the new ones equal H^TAH+R^TR=D. This proves (F), without changing any entry of W_+.

A reserve for a later extension is available:

\[
W_+\succeq
\frac{\min(a,s)}{(1+\|H\|_2)^2}I.
\tag{M}
\]

Indeed, the form equals \((x+Hy)^TA(x+Hy)+y^TSy\), and the inverse of the change \((x,y)\mapsto(x+Hy,y)\) has norm at most 1+||H||. One may replace ||H|| by ||C||+η/a in (M).

The test is sufficient, not necessary. A failure may come from a too loose estimate, from the choice of C, or from a real obstruction. The conclusion is not circular when a comes from an earlier certified step and (A) is checked on the arithmetic entries.

### Filling and genuine obstruction

The new dimensions realise S: they do not serve to add an arbitrary positive constant to D. If S has a negative direction, no Euclidean extension preserving A,B,D exists, even when adding dimensions indefinitely. If S is positive semidefinite, the same construction exists with rank(S) additional dimensions; the present strict test does not treat this boundary case exhaustively.

Example of an exact refusal: A=D=[1], B=[2] give S=[−3]. The two positive diagonals do not suffice. The ambient extension makes a compatible realisation possible when it exists; it does not remove an intrinsic incompatibility.

### A filling dynamics, with proved convergence

The lemma also allows an iterative version faithful to the PCE scheme. Once (A) is certified, fix R with R^TR=S, and bounds aI⪯A⪯bI. From any C_0, set

\[
C_{k+1}=C_k+\frac1b(B-AC_k),\qquad
Y_k=\begin{pmatrix}FC_k\\R\end{pmatrix}.
\]

The old family is always represented by F completed with zero rows. If H=A^{-1}B and E_k=B−AC_k, then E_{k+1}=(I−A/b)E_k. With the gauge

\[
d_k=\|A^{-1/2}E_k\|_F
=\|Y_k-Y_\infty\|_F,
\qquad Y_\infty=\begin{pmatrix}FH\\R\end{pmatrix},
\]

one gets d_{k+1}≤(1−a/b)d_k, since A commutes with I−A/b. The states themselves therefore converge, and their Gram matrix converges to the datum W_+. This is not merely the decrease of an indicator. For every k, the term in the new dimensions R stays present; the limit satisfies at the same time the interactions and the prescribed scalar products.

This dynamics is a classical Richardson method in the metric of A. It is a precise mathematical realisation of the local scheme: datum kept, defect measured, correction, limit state. It comes **after** the proof of compatibility S>0; it does not prove that compatibility in its place. The gauge d_k is not the spectral defect J of the article.

## 3. What makes the test arithmetic

For centres a,b and a width S_0>0, write

\[
g_a(r)=e^{-(r-a)^2/(2S_0^2)},\quad
\omega=e^{-(a-b)^2/(4S_0^2)},\quad m=(a+b)/2,
\quad g_0=\frac{S_0}{2\sqrt\pi}.
\]

The product equals \(g_ag_b=\omega e^{-(r-m)^2/S_0^2}\). The symmetrised real contribution of the explicit formula is

\[
P(a,b)=\omega\left[
2\Re e^{-(i/2-m)^2/S_0^2}
 +J(m)-g_0\log\pi
-2g_0\sum_{n\ge2}\frac{\Lambda(n)}{\sqrt n}
e^{-S_0^2\log^2n/4}\cos(m\log n)\right],
\]

where

\[
J(m)=\frac1{2\pi}\int_{\mathbb R}e^{-(r-m)^2/S_0^2}
\Re\psi(1/4+ir/2)\,dr.
\]

For the even wheels F_a=g_a+g_{-a}, the exact matrix is

\[
W_{ab}=2\bigl(P(a,b)+P(a,-b)\bigr).
\tag{W}
\]

This expression uses the explicit formula given in the article. No computed zero is needed to build W. The centres, midpoints, logarithms, poles, integrals and finite sums must be evaluated in intervals; the midpoints are not rounded without propagation of error.

### Elementary tail of the prime powers

For an integer X≥2, only Λ(n)≤log n is used. If

\[
\frac1{\log X}-\frac12-\frac{S_0^2\log X}{2}\le0,
\]

the function f(t)=log(t)t^{-1/2}exp(−S_0²log²(t)/4) decreases for t≥X. By sum–integral comparison,

\[
\sum_{n>X}\frac{\Lambda(n)}{\sqrt n}e^{-S_0^2\log^2 n/4}
\le T_X:=\frac{2}{S_0^2}e^{\ell/2-S_0^2\ell^2/4}
+\frac{\sqrt\pi}{S_0^3}e^{1/(4S_0^2)}
\operatorname{erfc}\left(\frac{S_0\ell}{2}-\frac1{2S_0}\right),
\quad\ell=\log X.
\tag{T}
\]

**Proof.** The logarithmic derivative has the sign of 1/log t−1/2−S_0²log t/2, which decreases. The substitution u=log t gives the integral of u exp(u/2−S_0²u²/4); completing the square and integrating gives (T). The tail in P(a,b) is therefore at most 2ωg_0 T_X in absolute value. The signs of the computed terms are kept; only the tail is bounded absolutely.

This bound is deliberately simple and sometimes costly. It avoids depending on a budget of the archive or on an explicit result about ψ(x).

### Archimedean tail

The classical series
\(\psi(z)=-\gamma-1/z+\sum_{k\ge1}z/[k(k+z)]\)
is given by [DLMF 5.7.6](https://dlmf.nist.gov/5.7.E6).
For z=1/4+ir/2, |1/z|≤4, |k+z|≥k, γ<1 and Σk^{-2}<2 give

\[
|\Re\psi(1/4+ir/2)|\le |\psi(1/4+ir/2)|<6+|r|.
\]

After integration over [m−LS_0,m+LS_0], the tail of J is thus at most

\[
\frac{S_0\sqrt\pi(6+|m|)\operatorname{erfc}(L)
+S_0^2e^{-L^2}}{2\pi}.
\tag{J}
\]

The finite integral is evaluated by Arb/Acb on the analytic continuation
\([\psi(1/4+iz/2)+\psi(1/4-iz/2)]/2\).

### Version with explicit matrix errors

If the approximations satisfy ||A−Â||≤ε_A, ||B−B̂||≤ε_B, ||D−D̂||≤ε_D, then, for fixed C,

\[
\eta\le\|\widehat B-\widehat AC\|+\varepsilon_B+\varepsilon_A\|C\|,
\]

\[
\kappa\ge\lambda_{\min}(\widehat D-\widehat B^TC-C^T\widehat B+C^T\widehat AC)
-\varepsilon_D-2\varepsilon_B\|C\|-\varepsilon_A\|C\|^2.
\]

One can also evaluate E and K directly in balls, as in the associated program. A floating-point solve proposes C; its binary coefficients are then exact data of the certificate. It brings no positivity hypothesis.

## 4. Lemma B: a distant extension always exists

Fix S_0>0 and a finite family of even wheels with centres a_1,...,a_n, whose arithmetic matrix A is strictly positive. Then there exists c_0 such that, for every c≥c_0, adding the even wheel of centre c gives a strictly positive matrix and a realisation extending the old one.

**Proof.** At fixed width, the absolute sum of the prime powers converges. Formula (W), the [classical asymptotics of ψ, DLMF 5.11.2](https://dlmf.nist.gov/5.11.E2), which gives Re ψ(1/4+ir/2)=log(|r|/2)+O(1/|r|), and the Gaussian localisation give

\[
D(c)=W_{cc}=\frac{S_0}{\sqrt\pi}\log(c/(2\pi))+O_{S_0}(1)\longrightarrow+\infty.
\]

The passage inside the integral is justified by separating |r−c|≤c/2 from its complement: the asymptotics is uniform there, and (J) controls the complement. This is also the mechanism of Theorem W of the article at fixed width.

For each fixed a_j, the poles stay bounded in the bracket, the prime sum is absolutely bounded, and the bound 6+|r| gives |J(m)|=O_{S_0}(1+|m|). Thus

\[
|B_j(c)|\le C_{S_0,a_j}(1+c)
\left(e^{-(c-a_j)^2/(4S_0^2)}+e^{-(c+a_j)^2/(4S_0^2)}\right)\longrightarrow0.
\]

Hence D(c)−||B(c)||²/a>0 for c large enough. Lemma A with C=0 applies.

**Effective constructivity.** The integer centres and the precisions/truncations are enumerated by interleaving. Each entry has converging enclosures by (T), (J) and certified integration. For a centre where the inequality is strict, a finite precision certifies it. The search therefore ends by finding an extension. One must not wait indefinitely for a certification at a first centre where it is impossible: the interleaving is necessary.

This procedure can be repeated to obtain an infinite chain of compatible realisations: the old vectors are included by adding zero coordinates. Each step uses only a finite number of additional dimensions. This compatibility gives a realisation on the algebraic union of the tests so chosen.

**Essential limit.** Nothing proves that these centres form a family sufficient for the Weil criterion. The search can choose wheels further and further away and avoid the difficult zones. This extension therefore in no way closes the Hand at every notch. The Hilbert completion and the continuity with respect to the analytic topology of the tests are two distinct questions.

## 5. PCE reading and the next obstruction

- **Presence:** compute A,B,D by the explicit formula and make E,K accessible, without modifying the data.
- **Convergence:** propose C, reduce the arithmetic uncertainty and correct E by A^{-1}E, or by the contracting dynamics made explicit in section 2. Its guarantee concerns this particular realisation, not an arbitrary PCE dynamics.
- **Emergence / filling:** realise S by the new coordinates R. The old realisation stays included, and all the new scalar products are satisfied.

This model gives a precise operational meaning to the extension of the ambient space and to the disappearance of a realisation defect. It does not by itself prove the identification with the spectral defect J of the manuscript, nor with all the structures of the topimatic zero-locus.

The next strong target is a **prescribed extension**, and not one chosen far enough away: prove the test at centres needed to form a sufficient family, possibly by adding a group of tests and controlling its Schur complement. Adding other tests cannot make positive a submatrix that is already negative. The arithmetic compatibility must be proved, not created by changing the datum.

## 6. Independent check

`arithmetic_extension.py` rebuilds the real Gram matrix of four even wheels from the prime powers, the poles and the archimedean integral. No zero and no archived matrix is read. The centres are 14,15,21,22, S_0=1.5; the integrals are truncated at L=12 and the certifying operations are done at 160 bits.

The program tests a seed, then three scalar extensions of Lemma A. It keeps all the interactions. The candidate C is obtained in floating point; the decision uses only the Arb balls. The bound a of the old matrix is 1/||A^{-1}||_F, valid because its positivity was proved at the previous step. The results and the budgets are recorded in `arithmetic_extension.json`.

With X=10^4, the last extension is not certified; a failed test does not prove negativity. With X=10^5 at 160 bits, without changing the centres or the width, the three extensions pass. The Schur bounds computed by the test are about 1.81764×10^-7, 1.57001×10^-3 and 6.85805×10^-15 respectively. These are Schur reserves, not the smallest eigenvalues of the full matrices.

A second computation at 256 bits and X=200000 confirms the three signs; the last enclosure is [6.8580482×10^-15 ± 3.91×10^-23]. The JSON provided corresponds to this second computation. It is reproduced by `python -c "import arithmetic_extension as m;m.ctx.prec=256;m.X=200000;m.run()"`, run in this folder. The simple command below reproduces the first computation and replaces the JSON with its results at 160 bits.

The factorisation in double precision fails on the last matrix, which is very ill-conditioned. A Cholesky factorisation in Arb balls succeeds; its enclosure is recorded, and the enclosure of F^TF−W contains zero entry by entry. This last inclusion is a consistency check, not by itself a proof of identity. The proof of the existence of the exact realisation rests on Lemma A and on the certified signs.

Run: `python arithmetic_extension.py`; dependencies: numpy and python-flint. The program uses the classical explicit formula as an analytic theorem, and the Arb/Acb libraries for rigorous arithmetic. It does not formalise these dependencies in Lean.
