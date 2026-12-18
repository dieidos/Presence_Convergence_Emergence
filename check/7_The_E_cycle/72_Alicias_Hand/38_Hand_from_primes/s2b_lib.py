"""Ball-arithmetic tools (python-flint/Arb) for the prime sum B and the bracket of Theorem W, as defined in Lean.

  B(S) = primeB S = sum_n Lambda(n) n^(-1/2) exp(-S^2 log^2 n / 4)                  (T01_01_Foundation)
  Phi(S, c) = fine aPsi (erfcB 6) (c - 6S) - 2 B(S),                                 (T04_05_WidthMonotonicity)
  fine a e x = log(x/2pi) - 1/x - (log(x/2) - 1/x + a + 1) e,                        (T16_01_FineBracket)
  S0W(c) = the root of Phi(., c) = eta_c on [1/log c, 6], eta_c = 4 sqrt(pi) log c e^((1/4 - c^2)/36)  (T04_08_WidthSign)
  0 <= aPsi <= 9/2                                                                   (aPsi_le, T16_13_RootCertificates)

Inputs: none beyond Arb, except the published bound of Nair (1982): lcm(1, ..., n) >= 2^n for n >= 7, hence
psi(x) >= (x - 1) log 2 for x >= 7.
"""
import math
from flint import arb

PI = arb.pi()


def prime_powers(N):
    """Weights Lambda(q) q^(-1/2) and log^2(q)/4 for every prime power q <= N, as balls."""
    sieve = bytearray(b'\1') * (N + 1); sieve[:2] = b'\0\0'
    for p in range(2, math.isqrt(N) + 1):
        if sieve[p]:
            sieve[p * p::p] = b'\0' * ((N - p * p) // p + 1)
    terms = []
    for p in range(2, N + 1):
        if sieve[p]:
            lp = arb(p).log(); q = p
            while q <= N:
                lq = arb(q).log()
                terms.append((lp / arb(q).sqrt(), lq * lq / 4))
                q *= p
    return terms


def B_partial(terms, S):
    """B_N(S): a lower bound of B(S) (every term is positive), decreasing in S."""
    s = arb(0); ss = S * S
    for w, l2 in terms:
        s += w * (-ss * l2).exp()
    return s


def B_tail(N, S):
    """Upper bound of sum_{n > N} Lambda(n) n^(-1/2) e^(-S^2 log^2 n/4).
    Lambda(n) <= log n, and u -> log u - u/2 - S^2 u^2/4 decreases for u >= 2, so the sum is at most
    int_{log N}^oo u e^(u/2 - S^2 u^2/4) du
      = e^(1/(4S^2)) [ (2/S^2) e^(-S^2 v0^2/4) + (1/S^2)(sqrt(pi)/S) erfc(S v0/2) ],  v0 = log N - 1/S^2."""
    assert math.log(N) >= 2
    ss = S * S; v0 = arb(N).log() - 1 / ss
    return (1 / (4 * ss)).exp() * (2 / ss * (-ss * v0 * v0 / 4).exp() + (PI.sqrt() / (ss * S)) * (S * v0 / 2).erfc())


def eta(c):
    return 4 * PI.sqrt() * c.log() * ((arb(1) / 4 - c * c) / 36).exp()


def phi_lower(terms, N, S, c):
    """Lower bound of Phi(S, c): aPsi <= 9/2, erfc(6) >= 0 and B <= B_N + tail."""
    x = c - 6 * S
    assert x > 2
    return (x / (2 * PI)).log() - 1 / x - ((x / 2).log() + arb(9) / 2 + 1) * arb(6).erfc() \
        - 2 * (B_partial(terms, S) + B_tail(N, S))


def G(S):
    """Lower bound of S^2 B(S) from Nair's bound: f(x) = x^(-1/2) e^(-S^2 log^2 x/4) decreases on [1, oo), so
    B = int psi (-f') dx >= log 2 int_7^oo f dx, and S^2 B(S) >= G(S) = log 2 sqrt(pi) S e^(1/(4S^2)) erfc(S log 7/2 - 1/(2S)).
    G is a product of positive functions decreasing on (0, 1/sqrt 2)."""
    return arb(2).log() * PI.sqrt() * S * (1 / (4 * S * S)).exp() * (S * arb(7).log() / 2 - 1 / (2 * S)).erfc()


def s2b_above(terms, target, s1, s_hi):
    """Certify S^2 B(S) > target for every S in (0, s_hi]: G(s1) > target on (0, s1] (s1 < 1/sqrt 2),
    and a^2 B_N(b) > target on each [a, b] of a bisection of [s1, s_hi]."""
    g = G(s1)
    assert s1 < 1 / arb(2).sqrt() and g > target, ('part A fails', g.str(10))
    stack = [(s1, s_hi)]; done = []
    while stack:
        a, b = stack.pop()
        v = a * a * B_partial(terms, b)
        if v > target:
            done.append((a, b, v - target))
        else:
            assert (b - a) > arb(2) ** -20, ('part B fails near', a.str(10), b.str(10))
            m = arb(((a + b) / 2).mid()); stack.append((m, b)); stack.append((a, m))
    done.sort(key=lambda t: float(t[0].mid()))
    worst = min(done, key=lambda t: float(t[2].lower()))
    return dict(s1=s1.str(20), G_s1=g.str(20), s_hi=s_hi.str(20), intervals=len(done),
                smallest_margin=worst[2].str(15), smallest_margin_on=[worst[0].str(20), worst[1].str(20)],
                holds=True)
