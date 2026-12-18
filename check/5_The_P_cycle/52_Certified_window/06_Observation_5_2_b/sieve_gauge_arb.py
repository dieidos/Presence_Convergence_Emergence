"""Observation 5.2.b, certified in balls (python-flint, Arb): python3 sieve_gauge_arb.py

State s = (S, G) = (1/2, g(. - 20)). Form read on the open set U_N (off infinity and the wheels p <= N):
  V_N(S, c) = poles + A(S, c) - (S/2 sqrt(pi)) log pi - (S/sqrt(pi)) sum_{p <= N} sum_{k >= 1} log p * p^{-k/2} e^{-S^2 (k log p)^2/4} cos(c k log p),
  poles = 2 Re e^{-((i/2 - c)/S)^2},  A(S, c) = (1/2pi) int_R e^{-((r - c)/S)^2} Re psi(1/4 + ir/2) dr.
The gauge read on U_N is delta_N = max(0, -V_N).

Explicit bounds (no float in the decisions):
  * Archimedean integral: acb.integral on [c - L, c + L] (analytic function; the poles of psi(1/4 + iz/2)
    are at z = i(2n + 1/2), at distance >= 1/2 from the real axis). Tail: |Re psi(1/4 + it)| <= |psi(1/4)| + 11/2 + log(|t| + 1)
    (Re psi(sigma+it) - psi(sigma) = sum_n t^2/((n+sigma)((n+sigma)^2 + t^2)), each term <= min(1/(n+sigma), t^2/(n+sigma)^3));
    log(|r|/2 + 1) <= log(|c| + 1) + |r - c|; int_L^inf e^{-u^2/S^2} du <= S^2/(2L) e^{-L^2/S^2} (Mills, erfc bound);
    int_L^inf u e^{-u^2/S^2} du = (S^2/2) e^{-L^2/S^2}.
  * Powers of a prime p: k <= K summed in balls; tail k > K <= 2 log p * p^{-(K+1)/2} e^{-S^2((K+1) log p)^2/4}.
  * k_S(c) by the zeros, under P4 (all zeros of height <= H = 3 000 175 332 800 are on the line):
    ordinates gamma_n by acb.zeta_zero (Arb); the zeros of height <= H give terms e^{-(gamma - c)^2/S^2} >= 0;
    beyond gamma_M, the number of zeros in [t, t + 1] is bounded by nu(t) = log((t+1)/2pi)/2pi + 2E(t+1) + 1,
    E(T) = 0.112 log T + 0.278 log log T + 2.51 (Trudgian 2014);
    possible zeros off the line, beyond H, give |term| <= e^{(1/4 - (t - c)^2)/S^2}.
  * Check at S = 1: the prime series up to X = 10^5, tail n > X by Abel summation with
    psi(x) < 1.03883 x (Rosser-Schoenfeld): sum_{n > X} Lambda(n) f(n) <= 1.03883 (X f(X) + int_X^inf f), f(t) = t^{-1/2} e^{-S^2 log^2 t/4},
    and int_X^inf f = int_{log X}^inf e^{u/2 - S^2 u^2/4} du, bounded by Mills.
"""
import json, math, time
from flint import arb, acb, ctx

ctx.prec = 200
PI = arb.pi()
H = arb(3000175332800)
t0 = time.time()


def ball(x):
    """Lower and upper bounds, rounded outward to 12 digits."""
    lo = float(x.lower()); hi = float(x.upper())
    return [math.floor(lo * 1e12) / 1e12, math.ceil(hi * 1e12) / 1e12]


def sign(x):
    return "> 0" if x > 0 else ("< 0" if x < 0 else "not certified")


def E(T):
    T = arb(T); return arb('0.112') * T.log() + arb('0.278') * T.log().log() + arb('2.51')


def nu(t):
    t = arb(t); return ((t + 1) / (2 * PI)).log() / (2 * PI) + 2 * E(t + 1) + 1


def pole(S, c):
    z = (acb(0, arb(1) / 2) - c) / S
    return 2 * (-(z * z)).exp().real


def arch(S, c, L=arb(10)):
    f = lambda z, analytic: (-(((z - c) / S) ** 2)).exp() * (acb(arb(1) / 4) + acb(0, 1) * z / 2).digamma()
    I = acb.integral(f, c - L, c + L, rel_tol=arb(2) ** -150)
    A = abs(acb(arb(1) / 4).digamma().real) + arb(11) / 2 + (abs(c) + 1).log()
    e = (-(L / S) ** 2).exp()
    tail = (A * S ** 2 / (2 * L) * e + S ** 2 / 2 * e) / PI      # (1/2pi) * 2 * int_L^inf
    return I.real / (2 * PI) + arb(0, tail.upper())


def const(S):
    return S / (2 * PI.sqrt()) * PI.log()


def wheel(p, S, c, K=60):
    lp = arb(p).log(); t = arb(0)
    for k in range(1, K + 1):
        t += lp / (arb(p) ** k).sqrt() * (-(S ** 2) * (k * lp) ** 2 / 4).exp() * (c * k * lp).cos()
    bound = 2 * lp * arb(p) ** (-arb(K + 1) / 2) * (-(S ** 2) * ((K + 1) * lp) ** 2 / 4).exp()
    return t + arb(0, bound.upper())


def primes(n):
    s = bytearray([1]) * (n + 1); s[0] = s[1] = 0
    for i in range(2, math.isqrt(n) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(n + 1) if s[i]]


def k_by_zeros(S, c, M=40):
    """Enclosure of k_S(c) under P4: [sum over the first M zeros, + upper bound of the tail]."""
    gam = [acb.zeta_zero(n).imag for n in range(1, M + 1)]
    assert all(g < H for g in gam)
    main = arb(0)
    for g in gam:
        main += (-((g - c) / S) ** 2).exp() + (-((g + c) / S) ** 2).exp()
    # Tail of the zeros on the line beyond gamma_M, then off the line beyond H (both signs of gamma).
    gM = gam[-1]
    m0 = int(gM.lower().floor().unique_fmpz())
    assert gM - c > 20
    tail = arb(0)
    for m in range(m0, m0 + 2000):
        tail += 2 * nu(m) * (-((arb(m) - c) / S) ** 2).exp()
    rest = arb(m0 + 2000) - c
    # Beyond m0 + 2000: the ratio of two successive terms is <= (nu(m+1)/nu(m)) e^{-(2(m-c)+1)/S^2} <= 2/e < 3/4,
    # so the sum is <= 4 times its first term (we take 1000 times).
    tail += 2 * nu(m0 + 2000) * (-(rest / S) ** 2).exp() * 1000
    # Possible zeros off the line, beyond H (same ratio): |term| <= e^{(1/4 - (t - c)^2)/S^2}.
    off = 2 * nu(H) * ((arb(1) / 4 - (H - c) ** 2) / S ** 2).exp() * 10
    # Lower bound: the zeros of height <= H are on the line (P4) and give terms >= 0;
    # only zeros off the line beyond H can be negative.
    return main - off, main + tail + off


out = {"state": "S = 1/2, G = g(· − 20)", "prec_bits": 200}

# --- S = 1/2, c = 20: the gauge along the sieve
S = arb(1) / 2; c = arb(20)
V = pole(S, c) + arch(S, c) - const(S)
vals = {}
for p in primes(61):
    V = V - S / PI.sqrt() * wheel(p, S, c)
    vals[p] = V
rows = {}
for p in (41, 43, 47, 53, 59, 61):
    v = vals[p]
    delta_pos = v < 0                     # delta_N = -V_N > 0 certified
    delta_zero = v > 0                    # delta_N = 0 certified
    rows[str(p)] = {"V_N": ball(v), "V_N_sign": sign(v),
                    "delta_N": ball(-v) if delta_pos else ([0.0, 0.0] if delta_zero else None),
                    "delta_N_certified": "δ > 0" if delta_pos else ("δ = 0" if delta_zero else "not certified")}
    print(f"N = {p:2d}  V_N = {v.str(12, radius=True)}  {sign(v)}  ->  {rows[str(p)]['delta_N_certified']}")
inc = vals[61] < vals[59]
print("delta increases from 59 to 61 (V_61 < V_59 < 0):", inc and vals[59] < 0)
out["sieve"] = rows
out["delta_increases_59_to_61"] = bool(inc and vals[59] < 0)

klo, khi = k_by_zeros(S, c)
kball = klo.union(khi)
print("k_{1/2}(20) under P4 in", ball(klo)[0], "...", ball(khi)[1], "; k > 0:", klo > 0)
out["k_half_20_P4"] = {"lower": ball(klo)[0], "upper": ball(khi)[1], "positive_certified": bool(klo > 0)}

# --- Check S = 1, c = 20: limit of the sieve (primes <= X + Abel tail) against the sum over the zeros
S1 = arb(1); X = 10 ** 5
V1 = pole(S1, c) + arch(S1, c) - const(S1)
for p in primes(X):
    V1 = V1 - S1 / PI.sqrt() * wheel(p, S1, c, K=max(2, int(math.log(X) / math.log(p)) + 3))
lX = arb(X).log()
fX = arb(X) ** (-arb(1) / 2) * (-(S1 ** 2) * lX ** 2 / 4).exp()
# int_{log X}^inf e^{u/2 - S^2 u^2/4} du: for u >= log X, u/2 - S^2 u^2/4 <= -(S^2/4 - 1/(2 log X)) u^2, Mills
a2 = S1 ** 2 / 4 - 1 / (2 * lX)
intf = (-(a2 * lX ** 2)).exp() / (2 * a2 * lX)
abel = arb('1.03883') * (arb(X) * fX + intf)
# the powers p^k > X of the primes p <= X are already in wheel (K large enough); the Abel tail covers all n > X
V1 = V1 + arb(0, (S1 / PI.sqrt() * abel).upper())
k1lo, k1hi = k_by_zeros(S1, c)
agree = (V1.lower() <= k1hi.upper()) and (k1lo.lower() <= V1.upper())
print("check S = 1: sieve", V1.str(12, radius=True), " zeros [", ball(k1lo)[0], ",", ball(k1hi)[1], "]  compatible:", agree)
out["control_S1_c20"] = {"sieve_limit": ball(V1), "zeros_P4": [ball(k1lo)[0], ball(k1hi)[1]], "compatible": bool(agree)}

out["seconds"] = round(time.time() - t0, 1)
json.dump(out, open(__file__.replace(".py", ".json"), "w", encoding="utf-8"), ensure_ascii=False, indent=1)
print("wrote", __file__.replace(".py", ".json").replace("\\", "/").split("/")[-1], f"({out['seconds']} s)")
