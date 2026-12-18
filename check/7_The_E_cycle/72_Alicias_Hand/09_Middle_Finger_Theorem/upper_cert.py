"""K(S): certified upper bound of k_S(c) for c ∈ [H, H+L], H = 3 000 175 332 800, L = 10, X = 10⁸ (Major theorem, § 8.3).

Same machinery as the window theorem (../../../5_The_P_cycle/52_Certified_window/07_Theorem_5_2_c/tour/window_tour.py, common_tour.py), taken on the upper side:
  2√π·k_S(c)/S ≤ A⁺ − 2·P_S(c),  P_S(c) = Σ Λ(n) n^{-1/2} e^{−S² log² n/4} cos(c log n),
  A⁺ = log((H+L+κS)/2π) + 2/(H−κS) + ε_κ(S, H+L) + erfc(κ)·log π + (4√π/S)·e^{(1/4−H²)/S²}   [in balls, upper bound]
  (Binet on the upper side: Re ψ(1/4+iy) ≤ log y + 1/(6y) + 1/(32y²) ≤ log y + 1/y for y ≥ 1; outside the window |Re ψ − log π| is bounded
   as on the lower side, hence ε_κ + erfc(κ) log π; poles in modulus.)
  Hence K(S) = (S/2√π)·(A⁺ − 2·P⁻), P⁻ a lower bound of P_S on [0, L] (in t = c − H):
  on [u, v], ℓ = v − u: P_S ≥ max(P(u) − |P'(u)|ℓ, P(v) − |P'(v)|ℓ) − M₂ℓ²/2 − errD·ℓ − errP  (errP contains the tail T₀),
  with the a priori budgets of window_tour (phases in balls, cos/sin/exp by rtrig: IEEE 754 only) for the head n ≤ X;
  the tail n > X is bounded uniformly by T₀ (closed form, in balls) and enters errP.
  The dyadic intervals of [0, L] are split as long as their bound is below τ = (sampled min) − tol.
Arb: phases (file), θ_X, a_ψ, κ, A⁺, tails, and K = (S/2√π)(A⁺ − 2·P⁻) from the A⁺ ball, written as a double rounded up.
Double precision with a priori error: P, P' at the points. Double: the final min over intervals (P⁻).
An exploratory pass (np.cos, not certified) fixes τ; the certified pass uses rtrig only.

Reads ../../../5_The_P_cycle/52_Certified_window/07_Theorem_5_2_c/phases.npz (python phases.py in that folder, about 30 s).
Usage: python -I upper_cert.py run S [S ...]   → out/upper_S{S}.json   (≈ 15–60 min per width)
       python -I upper_cert.py merge           → upper_cert_H.json
"""
import sys, os, json, math, time, glob
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '52_Certified_window', '07_Theorem_5_2_c', 'tour'), os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '52_Certified_window', '01_Illustration_of_method')]
import numpy as np
from common_tour import theta, a_psi, eps_kappa, kappa_for, tails, E52, E53, arb
from rtrig import rcos, rsin, rexp_neg, err_trig, err_weight, gamma

H = 3000175332800; Lw = 10.0; TOL = 2e-4
PH = os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '52_Certified_window', '07_Theorem_5_2_c', 'tour', 'phases.npz'); OUT = os.path.join(HERE, 'out')

def load():
    d = np.load(PH)
    g = dict(Lg=d['L'], ph=d['ph'], AW=d['Lam'] / np.sqrt(d['n'].astype(float)), rad=float(d['rad']), X0=int(d['n'].max()))
    N = len(g['Lg']); g['N'] = N; g['psiX_low'] = float(np.sum(d['Lam'])) * (1 - (N + 2) * E52); return g

def float_up(x):
    """A double >= every point of the ball x (its upper end, rounded towards +infinity). Read contract: the JSON number
    is >= the upper end both as the binary64 a JSON parser returns and as its shortest decimal text read exactly."""
    from decimal import Decimal; from fractions import Fraction
    v = x.upper(); m, e = v.man_exp(); vq = Fraction(int(m)) * Fraction(2) ** int(e); f = float(v)
    while Fraction(f) < vq or Fraction(Decimal(repr(f))) < vq: f = math.nextafter(f, math.inf)
    assert arb(f) >= v
    return f

def setup(S, g):
    """A priori budgets (window_tour.budgets) and A⁺ in balls."""
    Lg, N = g['Lg'], g['N']; Lmax = float(Lg.max()); CH = 2_000_000; nch = (N + CH - 1) // CH
    esum = (N + nch + 2) * E52; th = theta(g['X0'], 'E'); apsi = a_psi(); A0 = (arb(H) / (2 * arb.pi())).log()
    eph = g['rad'] + E52 * (2 * math.pi + 2 * Lw * Lmax)
    EC, ES = err_trig((2 * math.pi + Lw * Lmax) * (1 + gamma(4)) + g['rad'])
    w = g['AW'] * rexp_neg((S * Lg) ** 2 / 4)
    B0, B1, B2 = float(w.sum()), float((w * Lg).sum()), float((w * Lg * Lg).sum())
    T0, T1, T2 = tails(S, g['X0'], g['psiX_low'], th)
    wrel = err_weight((S * Lmax) ** 2 / 4)
    # difference from window_tour: the tail n > X is bounded uniformly in t by T₀ (|P_tail| ≤ T₀) instead of also entering
    # errD and M₂ (T₁, T₂); Taylor applies to the head n ≤ X only. This is equally rigorous and avoids ℓ < errD/tol.
    errP = B0 * (eph + EC + wrel + esum) + T0
    errD = B1 * (eph + ES + wrel + E53 + esum)
    M2 = B2 * (1 + wrel + 3 * E52 + esum)
    kap = kappa_for(S, H + Lw, apsi, A0); Sa = arb(S); cp = arb(H) + arb(Lw) + kap * Sa; cm = arb(H) - kap * Sa
    Ap = ((cp / (2 * arb.pi())).log() + 2 / cm + eps_kappa(kap, S, H + Lw, apsi) + arb(kap).erfc() * arb.pi().log()
          + 4 * arb.pi().sqrt() / Sa * ((arb('0.25') - arb(H) ** 2) / Sa ** 2).exp())
    return dict(w=w, wl=w * Lg, errP=errP, errD=errD, M2=M2, T0=T0, T1=T1, T2=T2, B0=B0, kappa=kap, Ap=Ap, Aplus=float_up(Ap), Aplus_ball=str(Ap),
                theta=float_up(th), a_psi=float_up(apsi))

def evalP(t, g, bd, certified):
    x = g['ph'] + t * g['Lg']
    if certified: return float(rcos(x) @ bd['w']), -float(rsin(x) @ bd['wl'])
    return float(np.cos(x) @ bd['w']), -float(np.sin(x) @ bd['wl'])

def lower_bound(u, v, pts, bd, certified):
    l = v - u; (pu, du), (pv, dv) = pts[u], pts[v]
    e = bd['errD'] * l if certified else 0.0          # errP (constant, tail n > X included) is subtracted at the end
    return max(pu - abs(du) * l, pv - abs(dv) * l) - bd['M2'] * l * l / 2 - e

def refine(g, bd, certified, tau=None, ivs=None):
    """Dyadic bisection of [0, L]: splits every interval whose lower bound is < τ (τ follows the sampled min if None)."""
    pts = {}; ivs = ivs or [(0.0, Lw)]
    def ev(ts):
        for t in ts:
            if t not in pts: pts[t] = evalP(t, g, bd, certified)
    ev(sorted({a for iv in ivs for a in iv}))
    while True:
        pmin = min(p for p, _ in pts.values()); T = (pmin - TOL) if tau is None else tau
        bad = [iv for iv in ivs if lower_bound(*iv, pts, bd, certified) < T]
        if not bad: break
        sb = set(bad); good = [iv for iv in ivs if iv not in sb]; new = []
        for u, v in bad: m = (u + v) / 2; new += [(u, m), (m, v)]
        ev([m for (_, m) in new[::2]]); ivs = good + new
    lb = min(lower_bound(*iv, pts, bd, certified) for iv in ivs) - (bd['errP'] if certified else 0.0)
    return pts, sorted(ivs), pmin, lb

def run(S):
    g = load(); t0 = time.time(); bd = setup(S, g); c = S / (2 * math.sqrt(math.pi))     # c: sampled diagnostics only
    pts0, ivs0, pmin0, _ = refine(g, bd, False)                      # exploration (np.cos), fixes τ
    tau = pmin0 - TOL; t1 = time.time()
    pts, ivs, pmin, Plow = refine(g, bd, True, tau=tau, ivs=ivs0)    # certified pass (rtrig + budgets)
    tmin = min(pts, key=lambda t: pts[t][0])
    Kb = arb(S) / (2 * arb.pi().sqrt()) * (bd['Ap'] - 2 * arb(Plow))  # in balls, from the A⁺ ball
    res = dict(S=S, H=H, L=Lw, X0=g['X0'], N=g['N'], kappa=bd['kappa'], theta=bd['theta'], a_psi=bd['a_psi'], Aplus=bd['Aplus'],
               Aplus_ball=bd['Aplus_ball'], errP=bd['errP'], T0_tail=bd['T0'], errD=bd['errD'], M2=bd['M2'], B0_head=bd['B0'], tol=TOL,
               tau=tau, P_min_sampled=pmin, t_at_min=tmin, P_lower_cert=Plow, points_explore=len(pts0), points_cert=len(pts), intervals=len(ivs),
               K_cert=float_up(Kb), K_cert_ball=str(Kb), K_sampled_noerr=c * (bd['Aplus'] - 2 * pmin),
               K_sampled_with_errP=c * (bd['Aplus'] - 2 * (pmin - bd['errP'])),
               seconds_explore=round(t1 - t0), seconds_total=round(time.time() - t0))
    os.makedirs(OUT, exist_ok=True); json.dump(res, open(os.path.join(OUT, f'upper_S{S}.json'), 'w'), indent=1)
    print(json.dumps(res), flush=True)

if __name__ == '__main__':
    if sys.argv[1] == 'run':
        for s in sys.argv[2:]: run(float(s))
    else:
        rows = sorted((json.load(open(f)) for f in glob.glob(os.path.join(OUT, 'upper_S*.json'))), key=lambda r: r['S'])
        json.dump(dict(H=H, L=Lw, X=10**8, note="K_cert = (S/2sqrt(pi))(A+ - 2 P_lower), P_lower certified (rtrig, a priori budgets incl. tail n>X); "
                       "final min over intervals in double; K_cert in balls, rounded up (binary64 and exact decimal reading)", rows=rows), open(os.path.join(HERE, 'data', 'upper_cert_H.json'), 'w'), indent=1)
        for r in rows: print(f"S={r['S']:.3f}  K_cert={r['K_cert']:.4f}  (sampled {r['K_sampled_with_errP']:.4f})  points={r['points_cert']}  {r['seconds_total']} s")
