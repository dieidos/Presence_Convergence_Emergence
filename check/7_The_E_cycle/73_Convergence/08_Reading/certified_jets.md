# Derived directions and remainders: arithmetic certificate of confluence

Computation of the first jets, for the family of even wheels with centres 14 and 21, width s=1.5. No certification of all orders, nor of RH.

## 1. Certified statement and preserved object

Let f_c(r)=exp(−(r−c)²/(2s²))+exp(−(r+c)²/(2s²)). The form Q is exactly the Weil form of the article. The old family U=(f_14,f_21) has matrix A>0, rebuilt beforehand from the prime powers. To add f_c, set b(c)=Q(U,f_c), d(c)=Q(f_c,f_c), σ(c)=d(c)−b(c)^TA^{-1}b(c).

For a=14 or a=21, the program computes **from the differentiated explicit formula**

\[
q_a=Q(U,\partial_a f_a),\quad D_a=Q(\partial_a f_a,\partial_a f_a),
\quad J_a=D_a-q_a^TA^{-1}q_a.
\]

It certifies J_a>0, then a constant M_3 such that |σ'''(c)|≤M_3 on |c−a|≤1. By Taylor,

\[
\sigma(a+t)\ge t^2\left(J_a-\frac{M_3|t|}{6}\right).
\tag{1}
\]

Taking a lower bound j_a>0 of J_a and a radius r_a≤min(1,3j_a/M_3), one gets

\[
\boxed{0<|t|\le r_a\quad\Longrightarrow\quad
\sigma(a+t)\ge \frac{j_a}{2}t^2>0.}
\tag{2}
\]

Every centre in this punctured neighbourhood therefore admits a Euclidean realisation that keeps the old vectors and all the scalar products prescribed by Q. There is **no positive minimal distance** to respect. At t=0, the new wheel is identical to an old one: σ=0, a redundant extension, with no new independent dimension.

The two neighbourhoods concern separate additions to U. They do not guarantee that an arbitrary number of nearby wheels can be added at the same time.

## 2. Arithmetic computation of the jets

Write P(u,v)=ω K(m), ω=exp(−(u−v)²/(4s²)), m=(u+v)/2, as in `arithmetic_extension.md`. For the even wheels W(u,v)=2[P(u,v)+P(u,−v)]. Then, with d=u−v,

\[
P_v=\omega\left(\frac{d}{2s^2}K+\frac12 K'\right),
\qquad
P_{uv}=\omega\left[\left(\frac1{2s^2}-\frac{d^2}{4s^4}\right)K+\frac14K''\right].
\]

Consequently

\[
Q(f_u,f'_a)=2[P_v(u,a)-P_v(u,-a)],\quad
Q(f'_a,f'_a)=2[P_{uv}(a,a)-P_{uv}(a,-a)].
\]

These derivatives are obtained analytically, with no finite difference between two nearly equal values.

The bracket K comprises the poles, the archimedean integral, −g_0 log π and the prime sum −2g_0Σw_n cos(m log n), with g_0=s/(2√π), w_n=Λ(n)n^{-1/2}exp(−s²log²n/4). The two derivatives of the sum bring −w_n log(n)sin(m log n) and −w_n log²(n)cos(m log n). The logarithms and the sums are computed in Arb balls.

### Prime tails of the derivatives

Since Λ(n)≤log n, for j=0,1,2 the absolute tail of the j-th derivative is bounded by

\[
\sum_{n>X}(\log n)^{j+1}n^{-1/2}e^{-s^2\log^2n/4}
\le I_{j+1}(X;1/2),
\]

where I_k(X;b)=∫_{log X}^∞u^k exp(bu−s²u²/4)du. This comparison applies as soon as (j+1)/log X−1/2−s²log X/2≤0. With l=log X and E=exp(bl−s²l²/4),

\[
I_0=\frac{\sqrt\pi}{s}e^{b^2/s^2}\operatorname{erfc}(sl/2-b/s),
\quad
I_k=\frac{2l^{k-1}E}{s^2}+\frac{2b}{s^2}I_{k-1}
+\frac{2(k-1)}{s^2}I_{k-2}.
\tag{3}
\]

The last term is absent for k=1. The recurrence follows from an integration by parts.

### Differentiated archimedean integrals

The Gaussian is differentiated under the integral, which its decay justifies, together with the bound |Re ψ(1/4+ir/2)|≤6+|r| established in the previous note from the series of ψ. The multipliers are 1, 2(r−m)/s² and 4(r−m)²/s⁴−2/s².

The integral is computed on [m−Ls,m+Ls] with L=12. To bound the tails, set H_k=∫_{|t|>L}|t|^k e^{-t²}dt. One uses

\[
H_0=\sqrt\pi\operatorname{erfc}(L),\ H_1=e^{-L^2},\
H_2=Le^{-L^2}+H_0/2,\ H_3=(L^2+1)e^{-L^2}.
\]

Before division by 2π, the three tails are at most

\[
s(6+|m|)H_0+s^2H_1,
\quad 2[(6+|m|)H_1+sH_2],
\]

\[
\frac{4(6+|m|)}sH_2+4H_3+
\frac{2(6+|m|)}sH_0+2H_1.
\]

The poles and their two derivatives are computed directly in Acb. No computed zero is given to the program.

## 3. Uniform remainder: a Cauchy bound

A small positive value of J_a is not enough: an effective bound on the remainder is needed. We use a deliberately coarse but uniform bound of the kernel W for complex centres.

For |Re u|,|Re v|≤C=23 and |Im u|,|Im v|≤1, the four Gaussian products give

\[
|W(u,v)|\le M:=8e^{9/(4s^2)}+
4e^{1/s^2}\left[g_0(6+C)+\frac{s^2}{2\pi}\right]
+4g_0e^{1/s^2}\log\pi+8g_0e^{1/s^2}V,
\tag{4}
\]

where V=Σ_{n≥2}Λ(n)√n exp(−s²log²n/4). For the poles, |g_u(i/2)g_v(i/2)|≤exp(9/(4s²)). For the real integral, the product has a factor at most exp(1/s²) and a Gaussian with real centre in [−C,C]. For the prime term, the transform of each product is bounded by g_0 exp(1/s²)exp(−s²log²n/4+log n). This proves (4).

For V, Λ(n) is bounded by log n, the integers 2 to 16 are summed, and I_1(16;3/2) is used in (3). The function log(t)√t exp(−s²log²t/4) decreases beyond 16 for s=1.5; the program checks the corresponding inequality.

The kernel is entire in its centres: on complex compact sets the series and integrals converge normally. Cauchy on the two discs of radius 1 gives, for real centres in [−22,22],

\[
|\partial_u^p\partial_v^q W(u,v)|\le p!q!M.
\]

Thus |d'''(c)|≤24M and ||b^{(k)}(c)||≤√n k!M. Since

\[
\sigma'''=d'''-2(b''')^TA^{-1}b-6(b'')^TA^{-1}b',
\]

a bound A⪰αI>0 gives

\[
\boxed{M_3=24M+\frac{24nM^2}{\alpha}.}
\tag{5}
\]

Here n=2 and α=1/||A^{-1}||_F, whose validity rests on the positivity of A, already certified. The domain |c−a|≤1, for a=14 or 21, is indeed included in [−22,22].

Finally σ(a)=σ'(a)=0 and σ''(a)=2J_a, since f_a belongs to U. Taylor with (5) proves (1) and (2).

## 4. Reproducibility and status

`jet_extension.py` rebuilds the jets from the prime powers up to X=200000 at 256 bits. It reads only the old matrix A, from the independent certificate `arithmetic_extension.json`, whose fingerprint it records. The recomputed values without derivation are compared with the earlier enclosures. It does not read the matrices of the archive of the article.

The signs of J_a, the bounds M,M_3 and the radii are all decided in balls, with no conversion to double precision. The results are recorded in `jet_extension.json`. Run: `python jet_extension.py`, with numpy and python-flint available as for the previous computation.

The certificate is conditional on the classical analytic theorems used (explicit formula, series of ψ, Cauchy, Taylor) and on the implementation of Arb/Acb. It is not a Lean formalisation. The inclusion of zero in the difference of two enclosures is a consistency check; the sign proofs use the computed bounds directly.

### Results

The two certificates pass. The values below are rounded down for the guarantees; the full balls are in the JSON.

| Centre a | J_a, approximate value | Guaranteed radius r | Bound for 0<|t|≤r |
|---|---:|---:|---:|
| 14 | 4.46465084847×10^-12 | 1.7430×10^-17 | σ(14+t)≥2.2323×10^-12 t² |
| 21 | 0.00493068905819 | 1.9249×10^-8 | σ(21+t)≥0.0024653 t² |

Around 14, the radius is smaller than the step of the usual doubles: the statement concerns real centres and is proved by Taylor, without trying to represent each centre on a floating-point grid. The computation does not prove that these radii are optimal.

## 5. Meaning of the filling, and limits

The new direction is not created by modifying Q. One subtracts from f'_a what the old family already represents: h_a=f'_a−UA^{-1}q_a. The number J_a=Q(h_a,h_a)>0 allows h_a to be realised in an additional dimension. When t is small, f_{a+t} brings this direction at order t; the reserve is therefore of order t². The certified remainder guarantees that it is not cancelled by the following terms.

This realises a precise case of the intuition: a locus of coincidence can carry a new direction, and the filling respects the existing relations. This J_a must not be identified with the spectral defect J of the manuscript.

We certify only the first jets at two centres of an old family of size two, and one addition at a time. The jet matrices of higher orders, the larger families, the uniformity in height and a family sufficient for RH are not established. The Cauchy bounds are coarse: the guaranteed radii may be tiny, without this indicating the real size of the domain of positivity.
