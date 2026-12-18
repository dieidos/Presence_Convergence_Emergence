"""Major theorem: separation r(δ) under (Sep), gap Δ(δ) under (Gap), threshold "no other zero off the line within L = 5".
K(S): at H, certified K (upper_cert_H.json); at 10¹³ and 10²⁰, numerical K (sampled min of P_S by the same dyadic
bisection in np.cos, without rounding budget; the tail n > X stays bounded by T₀), phases c₀·log n mod 2π computed here in balls.
The counting (major.py) is in double precision. Thresholds are rounded up (r to the hundredth, Δ to the thousandth).
Usage: python -I major_run.py cert [reference K, optional]  → major_H_cert.json, phi_check.json   (≈ 30 s)
       (main result: the widths 0.33 and 0.34; also all computed widths, and optionally a reference K for comparison)
       python -I major_run.py height 13     → major_H13.json (reads ../../../5_The_P_cycle/52_Certified_window/07_Theorem_5_2_c/phases.npz; phases + numerical K, ≈ 15–60 min)
       python -I major_run.py height 20     → major_H20.json
"""
import sys, os, json, math, time
HERE = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [HERE, os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '52_Certified_window', '07_Theorem_5_2_c', 'tour'), os.path.join(HERE, '..', '..', '..', '5_The_P_cycle', '52_Certified_window', '07_Theorem_5_2_c', 'window')]
import numpy as np
import major as mj

DELTAS = [0.28, 0.3, 0.35, 0.4, 0.45, 0.49]
R_GRID = np.round(np.arange(0.001, 5.0001, 0.001), 3); GAP_GRID = np.round(np.arange(0.0, 0.5001, 0.001), 3)

def analyse(Ks, c0):
    """Ks: list of (S, K). Returns r(δ), Δ(δ), threshold L = 5, and the detail per S."""
    E, D = mj.ED(c0); per = []
    for S, K in Ks:
        ph = mj.Phi(S)
        Osep = np.array([mj.O_sep(ph, r, E, D, c0) for r in R_GRID])
        O5 = mj.O_sep(ph, 5.0, E, D, c0)
        row = dict(S=S, K=K, O_sep_5=O5, delta_L5=S * math.sqrt(math.log((K + O5) / 2)), R_tail_log=mj.R_tail(S, c0)[1], r={}, gap={})
        for dl in DELTAS:
            W = 2 * math.exp(dl * dl / S**2); ok = np.nonzero(W - Osep > K)[0]
            row['r'][dl] = float(R_GRID[ok[0]]) if len(ok) else None
            g = None
            for G in GAP_GRID:
                if dl - G <= 0: break
                if W - mj.O_gap(ph, dl - G, E, D, c0) > K: g = float(G); break
            row['gap'][dl] = g
        per.append(row); print(f"S={S}: K={K:.4f} delta(L=5)={row['delta_L5']:.4f} r={row['r']} Delta={row['gap']}", flush=True)
        del ph
    best_r = {dl: min(((p['r'][dl], p['S']) for p in per if p['r'][dl] is not None), default=(None, None)) for dl in DELTAS}
    best_g = {dl: min(((p['gap'][dl], p['S']) for p in per if p['gap'][dl] is not None), default=(None, None)) for dl in DELTAS}
    bL = min((p['delta_L5'], p['S']) for p in per)
    return dict(c0=c0, E=E, D=D, mean_spacing=1 / D,
                separation={str(dl): (dict(r=v[0], r_up=math.ceil(v[0] * 100 - 1e-9) / 100, S=v[1], spacings=v[0] * D) if v[0] is not None else None)
                            for dl, v in best_r.items()},
                gap={str(dl): dict(Delta=v[0], S=v[1]) for dl, v in best_g.items()},
                delta_L5=dict(delta=bL[0], S=bL[1]), per_S=per)

def k_numeric(c0, Ss):
    """Phases c₀·log n mod 2π in balls (Arb), then numerical K by upper_cert (exploratory pass only)."""
    import upper_cert as uc
    from flint import arb, ctx
    ctx.prec = 128; os.makedirs(os.path.join(HERE, 'data'), exist_ok=True); fn = os.path.join(HERE, 'data', f'phases_{c0:.0e}.npz')
    if not os.path.exists(fn):
        d = np.load(uc.PH); n = d['n']; Lam = d['Lam']; t = time.time()
        twopi = 2 * arb.pi(); C = arb(int(c0)); ph = np.empty(len(n)); rad = 0.0
        for i, v in enumerate(n.tolist()):
            x = C * arb(v).log(); x = x - (x / twopi).floor() * twopi; ph[i] = float(x.mid()); rad = max(rad, float(x.rad()))
        np.savez(fn, n=n, L=d['L'], Lam=Lam, ph=ph, psiX=d['psiX'], rad=rad); print("phases", c0, "radius", rad, round(time.time() - t), "s", flush=True)
    uc.PH = fn; uc.H = int(c0); g = uc.load(); out = []
    for S in Ss:
        t = time.time(); bd = uc.setup(S, g); pts, ivs, pmin, _ = uc.refine(g, bd, False)
        K = S / (2 * math.sqrt(math.pi)) * (bd['Aplus'] - 2 * (pmin - bd['errP']))
        out.append(dict(S=S, K_numeric=K, P_min=pmin, T0=bd['T0'], Aplus=bd['Aplus'], points=len(pts), seconds=round(time.time() - t)))
        print(out[-1], flush=True)
    return out

if __name__ == '__main__':
    t0 = time.time()
    if sys.argv[1] == 'cert':
        rows = json.load(open(os.path.join(HERE, 'data', 'upper_cert_H.json')))['rows']
        Ks = [(r['S'], r['K_cert']) for r in rows]; H = rows[0]['H']
        res = dict(K_source='upper_cert_H.json (certified K)',
                   widths_033_034=analyse([k for k in Ks if k[0] in (0.33, 0.34)], H),   # the two widths 0.33 and 0.34
                   widths_all=analyse(Ks, H))
        if len(sys.argv) > 2:                                                          # reference K, for comparison
            eng = json.load(open(sys.argv[2], encoding='utf-8'))
            res['with_archive_K'] = analyse([(r['S'], r['K']) for r in eng['K_cert']], H); res['archive_middle_rows'] = eng['middle_rows']
        res['seconds'] = round(time.time() - t0)
        json.dump(res, open(os.path.join(HERE, 'major_H_cert.json'), 'w'), indent=1)
        phs = [mj.Phi(S) for S, _ in Ks[:3]] if len(Ks) >= 3 else [mj.Phi(S) for S, _ in Ks]
        n, v, w = mj.check_lipschitz(phs, 108000)
        json.dump(dict(draws=n, violations=v, worst_ratio_value_over_bound=w, S=[p.S for p in phs], h_d=mj.HD, h_delta=mj.HDL),
                  open(os.path.join(HERE, 'phi_check.json'), 'w'), indent=1)
        print("Lipschitz:", n, "draws,", v, "violations, worst ratio", w)
    else:
        e = int(sys.argv[2]); c0 = 10.0**e
        Ss = [float(s) for s in sys.argv[3:]] or [0.32, 0.33, 0.34, 0.35, 0.36, 0.38, 0.40, 0.43]
        kn = k_numeric(c0, Ss); res = analyse([(k['S'], k['K_numeric']) for k in kn], c0)
        res['K_source'] = 'numerical (sampled min, not certified)'; res['K_rows'] = kn; res['seconds'] = round(time.time() - t0)
        json.dump(res, open(os.path.join(HERE, f'major_H{e}.json'), 'w'), indent=1)
    print("time", round(time.time() - t0), "s")
