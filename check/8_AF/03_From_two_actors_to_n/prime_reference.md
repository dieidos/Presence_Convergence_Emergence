# A positive reference on the prime side

## Scope

A positive reference is built from the primes, and a comparison with the Weil form is certified on finite spaces of translates. No RH hypothesis enters the computations of this comparison. It proves none of the eighteen forms equivalent to RH of the article. The construction of the positive Gram matrix is classical; no general mathematical novelty is claimed.

The script `prime_reference.py` uses python-flint/Arb. The numerical certificates are not checked in Lean. The centre is the exact decimal rational

    x = 9878.218713195596715481518238918202175610

It is chosen from an earlier experiment, but neither the evaluation of W by the primes nor its tail bound uses the zeros. It differs very slightly from the exact midpoint of the two ordinates used in `alicia_balls.py`. S=6/5 and the centres are c_j=x+j/5, j=-m,...,m, n=2m+1, n≤15. The translates are g_S(z-c)=exp(-(z-c)²/(2S²)), with no prior symmetrisation of the centres. The full spectrum, of positive and negative signs, enters W.

## Results

At X=10⁷ (665,134 prime powers), the arithmetic tail per entry is below 7.494·10⁻³⁸; the ball computation, at 256 and at 512 bits, certifies the eight families (n=15 with preconditioning):

| Number of translates n | μ such that W−μR_X is positive definite |
|---|---|
| 1 | 1 |
| 3 | 2⁻⁵ |
| 5 | 2⁻¹¹ |
| 7 | 2⁻¹⁷ |
| 9 | 2⁻²³ |
| 11 | 2⁻²⁸ |
| 13 | 2⁻³⁵ |
| 15 | 2⁻⁴³ |

In particular, for **all** real vectors a of dimension 15,

    aᵀWa ≥ 2⁻⁴³ aᵀR_Xa,    2⁻⁴³ ≈ 1.1368683772161603·10⁻¹³.

This controls all the combinations of these 15 translates, not only a sample of coefficients. The decrease of the constants is not an asymptotic law: the constants are not optimised. The case n=15, undecided by direct LDL at X=10⁷, is decided by the congruence followed by the Gershgorin test.

The replay at 256 bits with the same preconditioning recovers the same eight constants; its 225 matrix balls cover those of the computation at 512 bits. The independent check by the zeros recomputes the 225 entries of W from the zeros; in each of the two archived certificates (prime_reference_10000000_256.json and prime_reference_10000000_512.json), each zero-side ball lies inside the corresponding prime-side ball. The tail bound on the zero side is below 8.116·10⁻⁷¹⁸.

## Construction and positivity of the reference

For q=p^a≤X, set w_q=(log p)/sqrt(q) exp(-S²(log q)²/4)>0, Z_X=Σw_q, and

    R_X(c,d) = Σ w_q cos((c-d)log q) / Z_X.

Then, for all real coefficients a_j,

    aᵀ R_X a = Σ w_q |Σ a_j exp(i c_j log q)|² / Z_X ≥ 0.

This identity does not depend on RH. R_X(c,c)=1. The restrictions of one matrix are compatible when centres are added. Strict positivity is certified for each of the families studied.

Caution: a fixed X gives a reference of finite rank. It cannot be strictly positive on all families of arbitrary size. A variant removes this obstacle:

    R̃_X(c,d) = exp(-(c-d)²/(4S²)) R_X(c,d).

Indeed, each term is the Fourier kernel of a sum of two strictly positive Gaussian densities, translated by ±log q. For distinct centres, the integral of the square of a nonzero exponential polynomial against this density is strictly positive. This variant is therefore positive definite on every finite family of distinct centres. It is not the reference used in the numerical table. Neither one automatically gives a lower bound for W.

## Evaluation of W and arithmetic tail

The Gaussian product identity gives W_ij=exp(-(c_i-c_j)²/(4S²)) k_S((c_i+c_j)/2). The explicit formula used is

    k_S(m) = 2 Re exp(-((i/2-m)/S)²)
             + (1/(2π)) ∫ exp(-((r-m)/S)²) Re ψ(1/4+ir/2) dr
             - (S/(2sqrtπ)) log π
             - (S/sqrtπ) Σ Λ(q)/sqrt(q) exp(-S²(log q)²/4) cos(m log q).

The finite sum includes all prime powers, not only the primes. An elementary bound, deliberately loose, avoids any hypothesis on their distribution: Λ(q)≤log q. If f(t)=(log t)t^(-1/2)exp(-S²(log t)²/4), then f decreases beyond X for the parameters used (the script checks 1/log X-1/2-S²log X/2<0). Thus

    Σ_(q>X) Λ(q)/sqrt(q) exp(-S²(log q)²/4) ≤ ∫_X^∞ f(t)dt
      = exp(1/(4S²)) [ (2/S²)exp(-S²v²/4) + (sqrtπ/S³)erfc(Sv/2) ],
    v=log X-1/S².

The absolute value of the cosine is bounded only in the tail; the signs are kept in the whole finite sum. The error per entry of W is at most S/sqrtπ times this tail, plus the archimedean error.

The archimedean integral is computed by `acb.integral` after r=m+St, on [-20,20]. The tail is bounded by

    S sqrtπ/(2π) exp(-400) [log(2+|m|+40S)+8].

Justification: the integral representation of ψ on the right and the recurrence ψ(z)=ψ(z+1)-1/z give |Re ψ(1/4+ir/2)|≤log(2+|r|)+7. For w=5/4+ir/2, the kernel 1/(1-e^(-t))-1/t lies between 0 and 1; its integral weighted by e^(-wt) has modulus ≤4/5. Then |1/z|≤4 and log|w|≤log(2+|r|). The Gaussian tails and the concavity of the logarithm give the bound shown, which is largely oversized. Source of the representation: [DLMF, §5.9(ii)](https://dlmf.nist.gov/5.9#ii).

## Matrix certification

Every verdict uses balls, with no binary64 conversion for a sign decision. An LDL elimination certifies strictly positive pivots. If it is undecided, the script can build an invertible triangular matrix T with dyadic coefficients from the midpoints, then check by balls the strict positive diagonal dominance of TMTᵀ. The midpoints serve only to choose T; the final check is on the full balls. A success proves M>0; a failure does not prove M≤0.

For μ=1,1/2,1/4,..., one checks W-μR_X>0. The constants found are certified lower bounds, not optimal eigenvalues. The comparison implies that of the corresponding Schur pivots: the pivot is the minimum of the quadratic form over the vectors whose last coordinate equals 1.

The JSON outputs record the matrices, the verdicts and the margins. `check_prime_reference.py` independently recomputes W on the zero side with a bounded infinite tail, and checks, for each of the two archived certificates, that each of the 225 zero-side balls lies inside the corresponding prime-side ball (so the two balls overlap). This check does not tighten the intervals of the proof on the prime side.

## What this does not settle: the notch below 1/2

The positive reference exists; the remaining problem is its control by W under arbitrary extension of the families and of the heights. A finite comparison does not give a uniform positive constant. The computed reference is not N, so none of these constants fits directly into the ±1 dichotomy.

The asymptotic computation of the difficulty is explicit. In the notation of the article, S_δ(c)=2δS₀(c)~δ/sqrt(log log c), and the absolute bound B(S) has the scale exp(1/(4S²))/S. Consequently

    B(S_δ(c)) = (log c)^(1/(4δ²)+o(1)).

A criterion of type W below the notch 1/2 therefore requires a signed control of P_(S_δ(c))(c) at the scale log c, instead of this larger absolute bound. The required ratio of scales is (log c)^(1-1/(4δ²)+o(1)). For δ=0.4, the exponent is -9/16; for δ=1/4, it is -3; for δ=0.1, it is -24. This computation measures the compensation to be established; it does not establish it. It does not impose a small absolute value of P: a very negative sum would be favourable.

No signed estimate valid for all heights beyond a threshold is obtained here. The density results, the computations at a fixed height and the completeness of a construction do not fill this quantification. N′ excludes a class of methods, not the possibility of another argument.

## Reproduction

    python prime_reference.py --cutoff 10000000 --bits 256
    python prime_reference.py --cutoff 10000000 --bits 512
    python check_prime_reference.py

The JSON files next to this note give the exact results and the versions used.
