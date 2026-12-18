# A collective Hand without separation: a common budget of zeros

Research note. Extension of the “middle finger” of the article, §8.3.

## Result and status

We obtain a collective bound that requires **no minimal distance between the selected pairs**, no separation from the other zeros, and no gap between their defects and those of the other zeros. Multiplicities are allowed. We require, on the other hand, that the selected pairs be concentrated in a small interval and have a minimal transverse defect.

The gain over the local bound used in the article is twofold: count the neighbourhood as a single interval, then deduct from the masking budget the zeros already present in the group studied. This gives an additional favourable term proportional to the size of the group.

The proof below is elementary and complete under the stated hypotheses. The evaluations of the new bound are done with Arb, at 192 bits, and checked at two other precisions. The fine table with K=4 is conditional on the upstream certificate of the article, not recomputed here. **Section 10 adds an independent analytic bound K<21 and a corollary that uses no numerical certificate of the archive.** Sections 11–12 use the count published at H. The last one obtains an exclusion of two pairs in a smaller zone, also without the certificate of the archive.

This is not a proof of RH, nor a removal of every geometric hypothesis. No bibliographic priority is claimed: this is an explicit extension of the argument of the manuscript, to be compared with existing work on local density and multiplicities.

## 1. Notation and contribution of a pair

Write the spectral coordinates of the zeros as gamma=x±i delta, with 0<delta<=m, m=1/2 for zeta. A pair means the two zeros symmetric with respect to the critical line, at the same positive ordinate, multiplicities counted. The conjugates of negative ordinate are also part of the total spectrum.

For S>0, the contribution of the pair to k_S(c) is

\[
2\exp\!\left(\frac{\delta^2-(x-c)^2}{S^2}\right)
\cos\!\left(\frac{2(x-c)\delta}{S^2}\right).
\]

A zero on the critical line brings a positive term. Set

\[
a=\frac{\pi S^2}{4m},\qquad b=2a.
\]

All the contributions are nonnegative when |x-c|<=a, whatever their defects in [0,m]. This zone is a sign zone, **not an empty zone**.

Assume that a group contains n pairs with

\[
|x_j-c|\le r<a,\qquad \delta_j\in[\delta_0,m].
\]

Each zero of the group contributes at least

\[
A=A(S,r,\delta_0,m)
=\exp\!\left(\frac{\delta_0^2-r^2}{S^2}\right)
\cos\!\left(\frac{2rm}{S^2}\right)>0.
\]

Indeed, the exponential is bounded below separately and the cosine is positive and decreasing on [0,pi/2]. The contribution of the group is therefore at least 2nA. The ordinates may coincide and the defects may differ.

## 2. Negative envelope, with no information on the other defects

Per zero, the negative contribution in absolute value is bounded by

\[
\varphi_m(d)=\max_{0\le\delta\le m}
e^{(\delta^2-d^2)/S^2}\max\{0,-\cos(2d\delta/S^2)\},\quad d=|x-c|.
\]

An explicit envelope is

\[
f(d)=\begin{cases}
0,&0\le d<a,\\
e^{(m^2-d^2)/S^2}[-\cos(2dm/S^2)],&a\le d\le b,\\
e^{(m^2-d^2)/S^2},&d>b.
\end{cases}
\]

Justification on [a,b]: when a contribution is negative, its phase lies in [pi/2,pi]. In this interval, -cos is positive and increasing with delta, as is the exponential. The maximum is therefore reached at delta=m. Beyond b the sign is dropped and the amplitude is used as the bound.

Let h be a decreasing majorant of f, constant equal to M on [0,a], with

\[
h(0)=M,\qquad J=\int_0^\infty h(d)\,\mathrm d d<\infty.
\]

The script builds h without floating-point optimisation: 4096 cells in [a,b], evaluations in balls, cumulative maximum of the upper bounds from right to left, then exact Gaussian tail. On [0,a], h equals the first maximum. This step definition is itself admissible; it is not a sampling assumed to represent the maximum.

## 3. Lemma of the common budget

Let N_c(t) be the number of zeros of the spectrum whose ordinate lies in [c-t,c+t], with multiplicity. Assume, for a<=t<=R,

\[
N_c(t)\le B+2Dt.
\]

The selected group belongs to each of these intervals. The number of remaining zeros there is therefore at most

\[
B+2Dt-2n.
\]

The sum of their negative contributions at distance at most R satisfies

\[
O_{\mathrm{loc}}\le (B-2n)M+2DJ.
\tag{1}
\]

**Proof.** One may count all the remaining zeros, including those on the critical line, which only increases the bound. For a<d<=R,

\[
h(d)=h(R)+\int_{(d,R]}(-\mathrm dh(t)).
\]

Summing, then using the centred count,

\[
O_{\mathrm{loc}}
\le h(R)(B+2DR-2n)
+\int_{(a,R]}(B+2Dt-2n)(-\mathrm dh(t)).
\]

Since h(a)=M, an integration by parts gives

\[
O_{\mathrm{loc}}
\le (B-2n)M+2D\left(aM+\int_a^R h(t)\,\mathrm dt\right)
\le (B-2n)M+2DJ.
\]

The jump points are treated with one-sided limits, or by bounding h with continuous decreasing approximations. At the ends of the counting intervals, one takes the limits of slightly enlarged intervals.

The lemma assumes neither independence of the zeros nor uniform distribution. It uses a single counting bound for a single interval. If its right-hand side became negative, the counting and group hypotheses would already be incompatible.

## 4. Theorem of the collective Hand

Under the hypotheses of sections 1 to 3, assume that the negative contribution at distance >R is at most T_R and that

\[
k_S(c)\le K.
\]

Then a group of n pairs is impossible as soon as

\[
\boxed{\quad 2n(A+M)>K+BM+2DJ+T_R.\quad}
\tag{MC}
\]

**Proof.** The sum over the zeros is real by symmetry. The group brings at least 2nA. All the rest brings at least -(B-2n)M-2DJ-T_R. Thus

\[
k_S(c)\ge2nA-(B-2n)M-2DJ-T_R.
\]

If (MC) holds, this lower bound exceeds K, a contradiction. The choice of the group need not exhaust the zeros of [c-r,c+r]: other zeros may lie there, without cancelling the argument.

The sufficient threshold is the smallest integer strictly greater than

\[
\frac{K+BM+2DJ+T_R}{2(A+M)}.
\]

It is a threshold of this certificate, **not the optimal threshold of mathematical exclusion**.

### Reading by the two fingers

What is used here is the middle finger, that is, the positive amplification of a group with phase close to zero, confronted with an arithmetic upper bound. This is not a general construction of a collective negative witness: it is an extension of the Hand in the wider sense of the manuscript, by its positive branch. The old thumb and its negative-sign witness are not invoked.

## 5. Count and tail for the window of the article

Take H=3 000 175 332 800, c in [H,H+10], R=20, m=1/2 and T_max=H+30.

To avoid depending on the more recent constants used in the article, the classical Rosser bound for |S(t)| is used,

\[
E_R(t)=0.137\log t+0.443\log\log t+1.588,
\]

at these heights. It appears in Table 1 of [Trudgian, arXiv:1208.5846v2](https://arxiv.org/pdf/1208.5846) (*J. Number Theory* 134 (2014), 280–292), with threshold 1467. Formula (2.5) of the same text bounds by 0.2/t the remainder between the main count and S(t). The conservative constants used are therefore

\[
B=2\left(E_R(T_{\max})+\frac{0.2}{H-R}\right),\qquad
D=\frac{\log(T_{\max}/2\pi)}{2\pi}.
\]

Indeed, the derivative of the main term N_0(t)=t/(2pi) log(t/(2pi))-t/(2pi)+7/8 is log(t/(2pi))/(2pi), positive and increasing in the window. Subtracting the two counting bounds at the ends gives N_c(t)<=2Dt+B. Numerically, B≈14.0230625624654 and D≈4.27996525106904.

For the tail, a deliberately very coarse bound suffices. The same count implies N(T)<=T² for T>=H. The number of zeros, of both signs of ordinate, in a slice R+j<|x-c|<=R+j+1 is therefore at most 2(c+R+j+1)². With q=exp(-2R/S²), one gets

\[
T_R\le 2(H+10+R+1)^2 e^{(m^2-R^2)/S^2}
\frac{1+q}{(1-q)^3}.
\]

We used (H+10+R+j+1)²<=(H+10+R+1)²(j+1)² and dropped the factor exp(-j²/S²). This bound includes the conjugates at negative ordinates. At S=0.34, it is below 2.790×10^-1477.

## 6. Numerical application and arithmetic dependence

The file `../../7_The_E_cycle/72_Alicias_Hand/09_Middle_Finger_Theorem/data/upper_cert_H.json` states K(0.34)=3.771247882232974 and K(0.33)=3.9372713145729668, for the whole window (balls, rounded up). We take **K=4** for both widths. The new evaluations do not import the code of the manuscript.

**Condition to keep with any citation of this table:** k_S(c)<=4 on the window must be ensured by the upstream certificate. Its full computation on the primes was not replayed; the final combination is computed in balls and rounded up. The extra margin does not replace a full check of the upstream error budgets.

At S=0.34, the envelopes built and certified give M≈3.41083518535741 and J<=1.56752151770140. For r=0.02, hence an interval of length 0.04:

| Minimal defect delta_0 of each pair | Number of pairs excluded from | Corresponding off-line zeros, at positive ordinate | Margin above K=4 at the first excluded integer |
|---|---:|---:|---:|
| 0.20 | 7 | 14 | >1.9287 |
| 0.30 | 6 | 12 | >1.3422 |
| 0.40 | 5 | 10 | >8.0401 |
| 0.45 | 4 | 8 | >7.3095 |
| 0.49 | 3 | 6 | >2.2214 |

The pair of negative ordinate imposed by conjugation is not included in n. It is already handled in the total sum and its tail.

The count N_c(r)<=B+2Dr alone still allows 14 zeros, that is seven pairs, for this radius. These exclusions are therefore not mere restatements of the counting ceiling.

For delta_0=0.49, S=0.34:

| Radius r | Length of the group 2r | Pairs excluded from |
|---|---:|---:|
| 0.02 | 0.04 | 3 |
| 0.05 | 0.10 | 4 |
| 0.10 | 0.20 | 4 |
| 0.15 | 0.30 | 7 |

The centres c may be taken in [H+r,H+10-r] if the whole group should also lie in the window; only c must belong to the window to apply the bound K.

### Worked example

Three pairs, possibly coinciding, of defect at least 0.49 and with ordinates in [c-0.02,c+0.02], force

\[
k_{0.34}(c)>6.2214.
\]

They are therefore incompatible with k_{0.34}(c)<=4. No gap around the group, no lower bound on its internal separation and no smaller maximal defect for the other zeros were assumed. The same reasoning covers one pair of multiplicity at least three.

This is not an exclusion of an arbitrary simple pair: with n=1, the margin stays negative. Two pairs are not excluded by this row either.

## 7. Why the common budget improves the estimate

With the same envelope h, an estimate separating the two sides and ignoring the group would allow the budget 2BM+2DJ. It would give the much weaker criterion 2nA>K+2BM+2DJ+T_R.

The single centred interval replaces 2B by B. The presence of the 2n zeros already selected then removes 2nM from the masking budget. **A member of the group thus has two effects: it provides a positive contribution and it reduces the masking capacity still available.**

This is a gain on the particular argument of the article. It proves neither the optimality of the new bound nor its novelty with respect to the whole literature.

## 8. Checks and reproducibility

- `cluster_hand.py`: construction of the envelopes, bounds and tables; dependency python-flint 0.9.0.
- `cluster_hand.json`: detailed results, positive margins and margins at the previous integer, distinction between non-empty thresholds and those already forbidden by the count.
- Per width: 50,000 checks of the negative envelope, 50,000 checks of the contribution of the group, 5,000 finite spectra built to respect the centred count. Zero violations. These checks do not replace the proofs.
- The case of three pairs, delta_0=0.49, r=0.02, S=0.34 keeps a margin >2 at 128 bits/1024 cells, 192 bits/4096 cells and 256 bits/8192 cells.
- The certification arithmetic does not convert intermediate results to float. Floats serve only for the random checks.
- M is the exact height of the step envelope actually built. M must not be rounded up without care when its coefficient B-2n is negative. J is bounded above and its subtracted coefficient is always positive.

## 9. Place in PCE and scientific scope

**Presence**: common count of the neighbourhood; the presence of the members of the group has a quantitative consequence in the inequality.

**Convergence**: choice of a Gaussian regard whose phase stays positive on the whole group and amplifies its transverse defect. The spectrum and the multiplicities are not modified.

**Exclusion certificate**: comparison of the collective spectral lower bound with the arithmetic upper bound of the same observable. This comparison is not, by itself, Emergence in the sense of the founding texts: it builds neither a filling of the zero-locus nor a stable global realisation of the constraints.

The correspondence describes a partial reading of the theorem. The collective Hand constrains the admissible obstructions; it does not yet realise the whole PCE dynamics. The constructive filling, its stability and its global compatibility remain to be established.

The mathematical conclusion obtained is a **local occupation bound for off-line pairs**. The obstacle changes form: one no longer needs to isolate a pair, but the present certificate requires enough concentrated transverse mass. Small, spread-out or small-defect groups remain open. The result is not uniform at every height; K must be available at the centre considered. No improvement of the best known zero-free region is claimed here.

The next precise problem is to reduce the threshold from three pairs to two then to one, or to extend the admitted radius, without degrading the arithmetic bound K. Matrix witnesses can be compared with this threshold, now explicit; their interest must be measured by a gain on the full margin, not on the spectral amplification alone.

## 10. Corollary independent of the numerical certificate of the article

### An explicit analytic upper bound

Theorem 12 of [Rosser–Schoenfeld (1962)](https://denisevellachemla.eu/Rosser-Schoenfeld-1962.pdf) gives psi(x)<C x for x>0, C=1.03883. Set f(x)=x^(-1/2) exp(-S² log²(x)/4), decreasing on [1,infty). By summation by parts,

\[
\sum_n\Lambda(n)f(n)
=-\int_1^\infty\psi(x)f'(x)\,dx
\le C\left(1+I(S)\right),
\]

where

\[
I(S)=\int_1^\infty f(x)\,dx
=\frac{\sqrt\pi}{S}e^{1/(4S^2)}
\operatorname{erfc}\!\left(-\frac1{2S}\right).
\]

This bound involves neither a list of primes nor a numerical phase at large height.

For the archimedean term, a very conservative bound may be taken. The representation of the digamma for Re z>0 is

\[
\psi_0(z)=\log z-\frac1{2z}
-\int_0^\infty\left(\frac1{1-e^{-t}}-\frac1t-\frac12\right)e^{-zt}\,dt.
\]

The notation psi_0 here denotes the digamma, to be distinguished from the Chebyshev function psi. For t>0, the kernel in parentheses lies between 0 and t/12: by the partial fractions of coth, it equals

\[
2t\sum_{n\ge1}\frac1{t^2+4\pi^2n^2}<\frac t{12}.
\]

With z=1/4+iy/2, the integral therefore has modulus <=4/3 and Re(-1/(2z))<0. One deduces

\[
\Re\psi_0(1/4+iy/2)\le\log(1+|y|)+4/3.
\]

After Gaussian averaging around c>=H, log(1+|c+Su|) is bounded by log(1+c)+S|u|/(1+c), whose mean is at most log(1+c)+S/(sqrt(pi)(1+c)). The negative term -log(pi) is also dropped. For c in [H,H+10], set therefore

\[
A_{\rm arch}=\log(1+H+10)+4/3+
\frac{S}{\sqrt\pi(1+H)}.
\]

The explicit formula, bounding the signed sum over the primes by its absolute value and the two poles by their moduli, gives

\[
k_S(c)\le
\frac S{2\sqrt\pi}\left(A_{\rm arch}+2C(1+I(S))\right)
+2e^{(1/4-H^2)/S^2}.
\tag{KA}
\]

At S=0.34, Arb gives: absolute sum <=93.435671, A_arch<=30.063026, and **K_analytic<20.806659<21**. This bound is deliberately coarser than that of the archive, but entirely separate from its certification campaign.

### Resulting exclusions without K=4

For r=0.02, S=0.34, c in [H,H+10], the combination of (MC) and (KA) excludes:

| Minimal defect of each pair | Pairs excluded from | Certified margin above K=21 |
|---|---:|---:|
| 0.40 | 6 | >5.6977 |
| 0.45 | 5 | >8.4490 |
| 0.49 | 4 | >7.7113 |

The three thresholds are below the ceiling of seven pairs allowed by the count alone. The thresholds of nine pairs at delta_0=0.20 and of eight at delta_0=0.30 bring nothing beyond the count: they are flagged as empty in the JSON, and are not presented as gains.

**Self-contained corollary.** In every interval [c-0.02,c+0.02] centred at c in [H,H+10], there are not four pairs of off-line zeros each with a defect >=0.49, multiplicities included. No separation is required. The proof uses the explicit formula, the classical counting and Chebyshev bounds above, and the Arb evaluations described; it uses neither the conjectural positivity nor the certificate K=4 of the manuscript.

This corollary does not claim to be new in the literature, nor to improve the best bound known by other methods. It shows that the collective Hand gives a non-empty exclusion without importing the numerical campaign of the article.

## 11. Anchoring at H: two pairs in a shorter zone

Theorem 1 of [Platt–Trudgian, 2020](https://arxiv.org/pdf/2004.09765) (*Bull. London Math. Soc.* 53 (2021), DOI 10.1112/blms.12460) provides both the verification on the line up to H and the count N(H)=12 363 153 437 138. This additional information can be used without assuming anything about the new zeros above H.

Take c=H+u with r<=u<=u_max<a, and a group whose ordinates are strictly >H. The negative contributions to the left of the centre would require d>a>u and would therefore have an ordinate <H: they do not exist. The zeros of negative ordinate are conservatively handled in the tail T_R.

For the other zeros on the right, the count at distance <=t is bounded by

\[
N(c+t)-N(H)-2n
\le B_H(u_{\max})+Dt-2n,
\]

with

\[
B_H(u_{\max})=N_0(H)-N(H)+B/2+Du_{\max}.
\]

Indeed, N_0(c+t)-N_0(H)<=D(u_max+t). The remainder B/2 used in section 5 is large enough for this count. Here

\[
N_0(H)-N(H)\approx-0.9006721284816732.
\]

The same proof gives the anchored criterion

\[
\boxed{2n(A+M)>K+B_H(u_{\max})M+DJ+T_R.}
\tag{MCH}
\]

At S=0.34, r=0.02, u_max=0.15, **under the external bound K=4**, the criterion excludes:

| Minimal defect | Pairs excluded from | Margin above 4 |
|---|---:|---:|
| 0.40 | 3 | >10.2312 |
| 0.45 | 2 | >2.5371 |
| 0.49 | 2 | >11.2379 |

The domain of the centres is [H+0.02,H+0.15]. The anchored count alone still allows three pairs in the group there: the exclusions of two pairs are not empty. The rows delta_0=0.20 and 0.30 lead to four pairs, already forbidden by the anchored count, and bring no gain.

With K=21 instead of 4, three pairs of defect >=0.49 are excluded in this same zone, with margin >16.7278, independently of the arithmetic certificate of the article.

This improvement is an **edge effect of the verified height**; it cannot be carried over to the whole window, nor to a general height, without restoring the negative contributions on the left side and providing a new counting anchor.

## 12. Integer count of the pairs: two pairs without the certificate K=4

(MCH) is improved by keeping the integer character of the number of pairs. Only the pairs that bring a negative contribution must be bounded; all the other terms can be dropped in a lower bound.

Write d_1<=d_2<=... for the distances to the centre of the remaining negative pairs on the right, with repetition in case of multiplicity. Since each pair uses two zeros and the selected group uses 2n,

\[
2n+2j\le N(c+d_j)-N(H)\le B_H+Dd_j.
\]

Thus

\[
d_j\ge \max\left(a,\frac{2n+2j-B_H}{D}\right).
\]

This is not an assumed separation between the pairs. It is a consequence of the count for the j-th remaining pair; several distances may be equal. By the decrease of h,

\[
O_{\rm loc}\le
2\sum_{j=1}^{J_0}
h\!\left(\max\left(a,\frac{2n+2j-B_H}{D}\right)\right),
\tag{OI}
\]

where it suffices to choose J_0 such that 2n+2J_0>B_H+DR. Adding terms beyond the real number of pairs only increases the bound. In the script, J_0=100 and the necessary inequality is checked in balls. The function h is constant on [0,a]: omitting the maximum with a in the code therefore does not change its value. The tail beyond R is always added.

Take this time

\[
S=0.30,\quad r=0.01,\quad
c-H\in[0.01,0.02],\quad \delta_0=0.49,\quad n=2.
\]

The analytic bound (KA) gives K<35.827730<36. The contribution of the group minus the budget (OI) and the tail is **greater than 37.6424**. The margin above 36 therefore exceeds **1.6424**.

**Second self-contained corollary.** For c in [H+0.01,H+0.02], there cannot be two pairs of defect >=0.49 in [c-0.01,c+0.01]. The selected ordinates are >H; if one of them were <=H, it would already be excluded by the verification of Platt–Trudgian. No internal separation and no separation from the other zeros above H is imposed.

The anchored count alone still allows three pairs in this interval: the gain is not empty. This result rests on the exact count published at H and on the verification below H, but not on the certificate K=4 of the article. The exclusion of a simple pair is not obtained by this method at the parameters tested.

The margins of this second corollary were recomputed at 128, 192 and 256 bits, with 1024, 4096 and 8192 cells; they all stay >1. The full values are in `anchored_integer_independent_corollary` of the JSON.

## Summary of the three levels of conclusion

| Version | Group excluded for delta_0=0.49 | Domain of the centres | Dependence on the certificate K of the article |
|---|---|---|---|
| Analytic collective, S=0.34 | 4 pairs, radius 0.02 | [H,H+10] | None; K<21 proved here |
| Fine collective, S=0.34 | 3 pairs, radius 0.02 | [H,H+10] | Yes; K<=4 taken as input |
| Anchored integer, S=0.30 | 2 pairs, radius 0.01 | [H+0.01,H+0.02] | None; K<36 proved here, count of Platt–Trudgian used |

The results are quantitative corollaries offered for mathematical review, with verification code. Their priority and their strength compared with the best existing local bounds remain to be established; their proof does not turn a numerical experiment on a synthetic spectrum into a claim about the true zeros.
