"""Certificate of Lambda_2 in which every number is derived by its law (Arb, python-flint).

Inputs (constants): H (C1); a, b, e_T (C2-C4); log 4 (C5, in theta_X);
X (C8, declared in lambda2_bounds.X0); precision (C10); u = 2^-53 (C11); base 2 (C12) and the
declared dyadic steps: 2^-8 in width, 2^-4 in distance.

Outputs, each by a law:
  kappa   : smallest integer with eps_kappa < 2u log(H/2pi)                         (V1)
  a_psi   : gamma_E + pi/2 + 3 log 2                                               (V2)
  t_G     : smallest 2^k gamma_1 with G(t)/2 <= gamma_1                            (V7)
  d1      : smallest dyadic point >= 2 G0 + gA with R2 < 1, range [0, H - d1]       (law of V8, order 2)
  G1      : fixed point G1 >= G(H - d1 - G1 - 1)
  mu2     : smallest dyadic point >= G1 + gB with R2 < 1, range [H - d1, H - mu2]   (law of V9, order 2)
  S2      : smallest dyadic point where the margin is positive, with its mu2        (law of V10, order 2)
Structure constants, all in closed form:
  sup|omega'| <= (3 sqrt3/8) psi'(1/4),  psi'(1/4) = pi^2 + 8 Catalan
  sup|omega''| <= 2 zeta(3, 1/4)
  c_e = e/(e-1) = sup_{0<t<=1} t/(1-e^{-t}) ;  1/(e-1) = sup_{t>=1} sqrt(t)/(e^t-1) ;  (e+1)/(e-1)
  gA, gB : closed-form maximisers of the lower bounds of the low range.
Writes lambda2_derived.json next to this script.
"""
import json, os, sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))   # lambda2_bounds.py sits next to this script
from flint import arb, acb, fmpq, ctx
import lambda2_bounds as L

ctx.prec = 100
H = arb(L.H)
A_T, B_T, E_T = arb("0.112"), arb("0.278"), arb("2.51")
U = arb(2) ** (-53)
PI = arb.pi()
E1 = arb(1).exp()
C_E = E1 / (E1 - 1)
GAMMA1 = acb.zeta_zero(1).imag
GAMMA2 = acb.zeta_zero(2).imag
A_PSI = arb.const_euler() + PI / 2 + 3 * arb(2).log()
SUP_W1 = 3 * arb(3).sqrt() / 8 * (PI**2 + 8 * arb.const_catalan())
SUP_W2 = 2 * arb(3).zeta(arb(1) / 4)


def Etr(T): return A_T * T.log() + B_T * T.log().log() + E_T
def Gfun(T): return 4 * PI * Etr(T) / (T / (2 * PI)).log()
def nu(t): return (1 / (2 * PI)) * ((t + 1) / (2 * PI)).log() + 2 * Etr(t + 1) + 1


def kappa_law():
    k = 1
    while True:
        x = H - k
        eps = ((x / 2).log() - 1 / x + A_PSI + 1) * arb(k).erfc()
        if eps < 2 * U * (H / (2 * PI)).log():
            return k
        k += 1


def tG_law():
    t = GAMMA1
    while not (Gfun(t) / 2 <= GAMMA1):
        t = 2 * t
    return t


def upper(x, j=4):
    """smallest multiple of 2^-j above the ball x"""
    q = 2**j
    n = int((x * q).ceil().unique_fmpz()) if (x * q).ceil().unique_fmpz() is not None else int(float((x * q).upper())) + 1
    return fmpq(n, q)


def tails(mu, S, nmax=400):
    """T_0, T_2: zeros of height > H (distance >= mu + n) and < -H (distance >= H + n)."""
    T0 = arb(0); T2 = arb(0)
    for n in range(nmax):
        cnt = nu(H + n)
        w = ((arb(1) / 4 - (mu + n) ** 2) / S**2).exp()
        wneg = ((arb(1) / 4 - (H + n) ** 2) / S**2).exp()
        T0 += cnt * (w + wneg)
        T2 += cnt * (w * ((mu + n + 1) ** 2 + arb(1) / 4) + wneg * ((2 * H + n + 1) ** 2 + arb(1) / 4))
    # remainder: ratio <= e^{-(2(mu+n)+1)/S^2} (1 + 1/n)^3 < 1/2  =>  remainder <= last term
    last0 = nu(H + nmax) * ((arb(1) / 4 - (mu + nmax) ** 2) / S**2).exp()
    return T0 + 2 * last0, T2 + 2 * last0 * ((2 * H + nmax + 1) ** 2 + 1)


def verified_moments(S, nmax=80):
    """M_0, M_2: verified zeros, counted by unit slices, at most nu(H) per slice, on both sides."""
    M0 = arb(0); M2 = arb(0)
    for n in range(nmax):
        w = (-(arb(n) ** 2) / S**2).exp()
        M0 += 2 * nu(H) * w
        M2 += 2 * nu(H) * w * (n + 1) ** 2
    last = 2 * nu(H) * (-(arb(nmax) ** 2) / S**2).exp() * (nmax + 1) ** 2
    return M0 + 2 * last, M2 + 2 * last


def cross(mu, S, M0, M2):
    T0, T2 = tails(mu, S)
    return 2 * M0 * T2 + 2 * M2 * T0 + 2 * T0 * T2, T0


def certificate(Sq, kappa, tG, B=None):
    S = arb(Sq)
    out = {"S": f"{Sq.p}/{Sq.q}"}
    M0, M2 = verified_moments(S)
    # --- low range, stage A: [0, H - d1]
    G0 = Gfun(tG)
    gA = -G0 + (G0**2 + S**2).sqrt()
    lowA = gA**2 * (-(G0**2 + (2 * G0 + gA) ** 2) / S**2).exp()
    d0a = GAMMA1.max(tG - GAMMA1) if hasattr(GAMMA1, "max") else GAMMA1
    low0 = (GAMMA2 - GAMMA1) ** 2 * (-(GAMMA1**2 + GAMMA2**2) / S**2).exp()  # c in [0, tG]: |g1-c| <= g1, |g2-c| <= g2
    assert tG - GAMMA1 <= GAMMA1 + arb("0.01") and tG <= 2 * GAMMA1 + arb("0.01")
    assert low0 > lowA
    d = upper(2 * G0 + gA)
    while True:
        cr, T0 = cross(arb(d), S, M0, M2)
        if cr < lowA and T0 < (-(G0**2) / S**2).exp():
            break
        d += fmpq(1, 16)
    d1 = arb(d)
    # --- fixed point G1
    G1 = Gfun(H - d1 - 1)
    for _ in range(60):
        G1 = Gfun(H - d1 - G1 - 1)
    G1u = arb(upper(G1, 20))
    assert Gfun(H - d1 - G1u - 1) <= G1u
    # --- stage B: [H - d1, H - mu2]
    gB = (-G1u + (G1u**2 + 2 * S**2).sqrt()) / 2
    assert gB <= 1
    lowB = (2 * gB) ** 2 * (-2 * (G1u + gB) ** 2 / S**2).exp()
    m = upper(G1u + gB)
    while True:
        cr, T0 = cross(arb(m), S, M0, M2)
        if cr < lowB and T0 < (-(G1u**2) / S**2).exp():
            break
        m += fmpq(1, 16)
    assert arb(m) <= d1
    mu2 = arb(m)
    # --- high range: c >= c0 = H - mu2
    c0 = H - mu2
    x = c0 - kappa * S
    y0 = x / 2
    eps_k = ((x / 2).log() - 1 / x + A_PSI + 1) * arb(kappa).erfc()
    A = (x / (2 * PI)).log() - 1 / x - eps_k
    slope = 1 / y0 + 3 * arb(3).sqrt() / 8 / y0**2
    eps1 = (slope + SUP_W1 * arb(kappa).erfc()) / 2
    eps2 = (3 * slope / y0 + SUP_W2 * arb(kappa).erfc()) / 4
    Vneg = SUP_W1 * S * (-(c0**2) / S**2).exp() / 4
    loss_arch = (eps2 * S**2 * C_E / 2 + eps1 * S * (2 * C_E).sqrt()).max(eps1 * S / (E1 - 1)) + Vneg * C_E
    P0 = 2 * ((arb(1) / 4 - c0**2) / S**2).exp()
    P1 = P0 * 2 * (c0 + 1) / S**2
    P2 = P0 * ((2 * (c0 + 1) / S**2) ** 2 + 2 / S**2)
    uu = S / (2 * PI.sqrt())
    loss_pole = (P0 * (E1 + 1) / (E1 - 1) + P2 * S**2 * C_E / 2 + P1 * S * (2 * C_E).sqrt()) / uu
    B0, B2 = L.B(S, 0), L.B(S, 2)
    margin = A - 2 * B0 - S**2 * B2 - loss_arch - loss_pole
    out.update(G0=G0.str(8), gA=gA.str(8), d1=str(d), G1=G1u.str(10), gB=gB.str(8), mu2=str(m),
               eps1=eps1.str(6), eps2=eps2.str(6), arch_loss=loss_arch.str(6), pole_loss=loss_pole.str(6),
               A=A.str(12), B0=B0.str(12), B2=B2.str(12), margin=margin.str(10), ok=bool(margin > 0))
    return out


if __name__ == "__main__":
    kappa = kappa_law(); tG = tG_law()
    head = dict(kappa=kappa, a_psi=A_PSI.str(12), gamma1=GAMMA1.str(12), tG=tG.str(10),
                sup_omega1=SUP_W1.str(10), sup_omega2=SUP_W2.str(10), c_e=C_E.str(10), X=L.X0)
    print(head, flush=True)
    res = [head]; n = 219; last = None
    while n > 200:
        r = certificate(fmpq(n, 256), kappa, tG)
        print(r, flush=True)
        if not r["ok"]:
            res.append(r); break
        last = r; n -= 1
    res.append({"S2": last["S"], **last})
    json.dump(res, open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "lambda2_derived.json"), "w"), indent=1)
    print("S2 =", last["S"], " mu2 =", last["mu2"], " d1 =", last["d1"])
