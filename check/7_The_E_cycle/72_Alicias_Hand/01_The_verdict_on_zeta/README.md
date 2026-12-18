# A signed witness at step 73 of the calendar

At width $S=2$, the centres $14,21$ and the coefficients $1,-1$ are fixed. For this request on ζ, the Arb enclosure gives $Q(G)=2.00356271826\pm4.44\cdot10^{-12}$. The step $m=73$ of the `verdictC` calendar gives a radius $r_m=0.996068293158302\pm4.71\cdot10^{-16}$. The margin $Q(G)-2r_m$ is strictly positive. The mathematical verdict at this step is therefore **Positive**. The width, the centres and the coefficients kept their values throughout the computation.

## Reproduce

From this directory, with Python and `python-flint==0.9.0`, run `python -B verify.py`. The JSON output, the exact inputs and the balls obtained are in [result.json](results/result.json). The reference run, in November 2026 under Windows, took about nine seconds. The script works at 96, 128 and 160 bits. The decisions use the Arb intervals before their conversion to text.

## Computing Q from the primes

The computation uses the smoothed density identity of ζ with the polarised form of the primes. Here it gives $Q=k(14)+k(21)-2e^{-49/16}k(35/2)$. For each centre $c$, the script evaluates in the same normalisation the poles, the archimedean term, the $\log\pi$ term and the sum over all prime powers $p^j\le N$. It bounds the tail beyond $N$ by `primeRadiusClosed`. Its conditions $N\ge8$ and $\kappa_N=2\log N-1/2>0$ are checked. The computations use the explicit formula and proven estimates for ζ. No zero ordinate and no hypothesis on the location of the zeros enters the script. [Volume identity](../../../../proof/Proof/8_AF/AF_17_Topimatics.lean) · [Prime weights and archimedean term](../../../../proof/Proof/1_Framework/T01_01_Foundation.lean) · [Prime tail](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_04_ClosedRadius.lean)

On the window $[c-Sb,c+Sb]$, Acb integrates the Gaussian multiplied by the half-sum of the two digammas $\psi(1/4+ir/2)$ and $\psi(1/4-ir/2)$. Their sum gives the real part on the real axis and makes it possible to integrate a meromorphic function. For the tail, `abs_phi_sub_phiM` at order zero gives $|\operatorname{Re}\psi(1/4+ir/2)|\le6+|r|$, since $|\phi_0(r)|\le4$. Integrating the Gaussian envelope after the translation $r=c+u$, the error before division by $2\pi$ is bounded by

$$
(6+|c|) S\sqrt\pi\,\operatorname{erfc}(b)+S^2 e^{-b^2}.
$$

The two settings $(N,b)=(32,5)$ then $(256,8)$ give compatible intervals. [Digamma estimate](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_02_DigammaApprox.lean)

## Independent check

A second method evaluates each real integral by 256 bounded rectangles, without calling the digamma or the Acb integrator. On each positive cell, $\phi_{256}$ is increasing by its rational sum. The values at the endpoints enclose it. The error towards the digamma is at most $(2+|r|)/257$. The computation reuses the Gaussian tail envelope above. With $N=128$, it factorises the integers separately by trial division. For the tail it bounds $\Lambda(n)$ by $\log n$. The function $(\log x)e^{-(\log x)^2}/\sqrt{x}$ is decreasing on $x\ge128$, so the tail is bounded by its integral from 128. With $L=\log128$ and $\kappa=2L-1/2$, this is at most $e^{L/2-L^2}(L/\kappa+1/\kappa^2)$, by the change of variable $\log x=L+u$ and $e^{-u^2}\le1$. The ball obtained by this method is $2\pm0.157$. It confirms the sign and contains the refined ball. It shares the explicit formula, the polarisation and the ball arithmetic library with the first check.

## Application to the Lean calendar

The step $m=73$ imposes $N=m+8=81$, $M=m=73$, $R=S(m+1)=148$ and $n=(m+1)^5=2\,219\,006\,624$. The script evaluates `closedQRadius` at these parameters, with $C=35$ and the mass $2+2e^{-49/16}$. The calendar and the truncation of the oracle are two independent choices. `Q_ball_closed` gives $|Q-Q_{\rm calc}|\le r_m$. The verified margin $Q-2r_m>0.0114261$ implies $Q_{\rm calc}-r_m>0$. This implication is the positive branch of `Topimatic.PointOne.verdictC_of_external_bounds`. It avoids adding up the $2\,219\,006\,624$ rectangles of the calendar for each input. [Definition of the archimedean radius](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_03_ArchBall.lean) · [Criterion at a fixed step](../../../../proof/Proof/6_The_C_cycle/64_Collective_reception/A10_06_ClosedVerdict.lean)

Lean checks the implication for valid external bounds. The values shown come from the Python script and from Arb, outside the Lean kernel. The experiment establishes an instance of this criterion by relying on these ball computations. It measures neither the verdict returned by the engine nor its behaviour on other requests.

## Layout

- [`lean/`](lean/): the seven Lean checks of the verdict
- [`results/`](results/): the outputs that the steps compare
