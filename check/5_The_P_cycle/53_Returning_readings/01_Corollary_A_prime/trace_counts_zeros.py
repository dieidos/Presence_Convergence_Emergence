"""Trace counts zeros: numerical checks of the Gaussian lattice identity, the trace bound
and the explicit-formula trace (zeros side against primes side).

Inputs: ../../../data/gammas.npy (the first 500 ordinates of the zeta zeros, compared with
python-flint). Every other zero is recomputed with python-flint; primes up to 1e8 are
sieved here. Output: results.json next to this script.
"""
import os, sys, json, math, time
os.environ.setdefault("OMP_NUM_THREADS", "2")
os.environ.setdefault("OPENBLAS_NUM_THREADS", "2")
import numpy as np
import mpmath as mp
from flint import acb

HERE = os.path.dirname(os.path.abspath(__file__))
GAMMAS = os.path.join(HERE, "..", "..", "..", "data", "gammas.npy")
OUT = os.path.join(HERE, "results.json")
u = 2.0 ** -53
R = {}

def N(x):
    return float(x)

def dump():
    json.dump(R, open(OUT, "w", encoding="utf-8"), indent=1, ensure_ascii=False, default=str)

# ---------- general forms, high precision ----------
def eps_full(S, h):
    """epsilon_S(h) = sum over k != 0 of exp(-pi^2 k^2 S^2/h^2 + pi|k|/h)."""
    s, k = mp.mpf(0), 1
    while True:
        t = 2 * mp.exp(-mp.pi**2 * k**2 * S**2 / h**2 + mp.pi * k / h)
        s += t
        if k * mp.pi * S**2 / h > 1 and t < s * mp.mpf(10) ** (-mp.mp.dps + 5):
            return s
        k += 1

def tau_old(S, L):
    return mp.exp((mp.mpf(1) / 4 - L**2) / S**2) / (mp.sqrt(mp.pi) * (1 - mp.exp(-L / S)))

def tau_gen(S, L, h):
    return 2 * h / (S * mp.sqrt(mp.pi)) * mp.exp((mp.mpf(1) / 4 - L**2) / S**2) / (1 - mp.exp(-2 * L * h / S**2))

def omega_direct(z, S, h, a):
    """(h/S sqrt pi) times the sum over the whole lattice a + h Z."""
    x, y = mp.re(z), mp.im(z)
    D = S * mp.sqrt(y**2 / S**2 + mp.mp.dps * mp.log(10) + 5)
    n0 = int(mp.floor((x - a - D) / h))
    n1 = int(mp.ceil((x - a + D) / h))
    s = mp.mpc(0)
    for n in range(n0, n1 + 1):
        s += mp.exp(-(z - a - n * h) ** 2 / S**2)
    return h / (S * mp.sqrt(mp.pi)) * s

def omega_dual(z, S, h, a):
    """1 + sum over k != 0 of exp(-pi^2 k^2 S^2/h^2) exp(2 pi i k (z-a)/h)."""
    s = mp.mpc(1)
    w = z - a
    kpeak = abs(mp.im(z)) / (mp.pi * S**2 / h) if True else 0
    kmax = int(kpeak + mp.sqrt(mp.mp.dps * mp.log(10) + 5) * h / (mp.pi * S)) + 3
    for k in range(1, kmax + 1):
        e = mp.exp(-mp.pi**2 * k**2 * S**2 / h**2)
        s += e * (mp.exp(2j * mp.pi * k * w / h) + mp.exp(-2j * mp.pi * k * w / h))
    return s

def t1():
    t0 = time.time()
    mp.mp.dps = 420
    Ss = ["0.02", "0.05", "0.1", "0.2", "0.5", "1", "3", "10"]
    rs = ["0.125", "0.25", "0.5", "1", "2"]
    ys = ["0", "0.25", "0.49", "0.4999"]
    ph = ["0", "0.25", "0.5", "0.75", "0.137"]
    worst_id = mp.mpf(0); viol = 0; n = 0; worst_ratio = {}
    for Ss_ in Ss:
        S = mp.mpf(Ss_)
        for r_ in rs:
            h = S * mp.mpf(r_)
            e = eps_full(S, h)
            sup = mp.mpf(0)
            for y_ in ys:
                for p_ in ph:
                    a = mp.mpf("0.3")
                    z = mp.mpc(a + mp.mpf(p_) * h + 7 * h, mp.mpf(y_))
                    wd, wp = omega_direct(z, S, h, a), omega_dual(z, S, h, a)
                    dev = abs(wd - wp) / max(abs(wp), mp.mpf(10) ** (-300))
                    worst_id = max(worst_id, dev)
                    d = abs(wd - 1)
                    sup = max(sup, d)
                    if d > e:
                        viol += 1
                    n += 1
            worst_ratio[f"S={Ss_},h/S={r_}"] = {"eps": mp.nstr(e, 5), "sup|w-1|": mp.nstr(sup, 5), "ratio": mp.nstr(sup / e, 5)}
    R["T1"] = {"points": n, "max_rel_dev_direct_dual": mp.nstr(worst_id, 3), "threshold": "1e-40",
               "violations_|w-1|<=eps": viol, "ratios": worst_ratio, "passed": bool(worst_id <= mp.mpf(10) ** -40 and viol == 0)}
    print("T1", R["T1"]["points"], R["T1"]["max_rel_dev_direct_dual"], viol, round(time.time() - t0, 1), flush=True)

def t2_abc():
    mp.mp.dps = 60
    S = mp.mpf(1) / 2; h = S / 2
    e = eps_full(S, h)
    e3 = 3 * mp.exp(-4 * mp.pi**2 + 4 * mp.pi)
    pref = h / (2 * S * mp.sqrt(mp.pi))
    R["T2abc"] = {
        "prefactor_minus_1/4rpi": mp.nstr(pref - 1 / (4 * mp.sqrt(mp.pi)), 3),
        "exponent_k1": mp.nstr(-mp.pi**2 * S**2 / h**2 + mp.pi / h, 12),
        "expected_-4pi2+2pi/S": mp.nstr(-4 * mp.pi**2 + 2 * mp.pi / S, 12),
        "eps_new": mp.nstr(e, 6), "eps_paper_3exp": mp.nstr(e3, 6),
        "tau_1/2(2)": mp.nstr(tau_old(S, mp.mpf(2)), 6),
        "tau_gen_minus_tau_old_at_S/2": mp.nstr(tau_gen(S, mp.mpf(2), h) - tau_old(S, mp.mpf(2)), 3),
        "passed": bool(e <= mp.mpf("6.2e-12") and e3 <= mp.mpf("6.2e-12")),
    }
    print("T2abc", R["T2abc"], flush=True)

# ---------- zeros ----------
def zeros():
    g = np.load(GAMMAS)
    zs = acb.zeta_zeros(1, 560)
    fl = np.array([float(z.imag.mid()) for z in zs])
    R["zeros"] = {"n_gammas": int(g.size), "max_dev_gammas_flint_500": float(np.max(np.abs(g[:500] - fl[:500]))),
                  "gamma_498": float(fl[497]), "gamma_499": float(fl[498]), "gamma_500": float(fl[499]), "gamma_560": float(fl[559]),
                  "N_in_[10,810]": int(np.sum((fl >= 10) & (fl <= 810)))}
    print("zeros", R["zeros"], flush=True)
    return fl

def Q_zero(c, S, g):
    """Q_S(F_{S,c}) on the zeros side, all zeros on the line, g > 0, c an array."""
    d = g[None, :]
    c = c[:, None]
    return 2 * np.sum(np.exp(-(d - c) ** 2 / S**2) + np.exp(-(d + c) ** 2 / S**2) + 2 * np.exp(-(d**2 + c**2) / S**2), axis=1)

def trace_zero(c, S, h, g, pref=None):
    if c.size == 0:
        return 0.0
    al = h / (2 * S * math.sqrt(math.pi)) if pref is None else pref
    return al * float(np.sum(Q_zero(c, S, g)))

# ---------- primes ----------
def prime_powers(X):
    t0 = time.time()
    m = (X - 1) // 2
    sieve = np.ones(m + 1, dtype=bool)  # i -> 2i+1
    sieve[0] = False
    for i in range(1, (int(X**0.5) + 1) // 2 + 1):
        if sieve[i]:
            p = 2 * i + 1
            sieve[(p * p - 1) // 2 :: p] = False
    p = 2 * np.nonzero(sieve)[0].astype(np.float64) + 1
    del sieve
    p = np.concatenate(([2.0], p))
    p = p[p <= X]
    logs, lamb = [np.log(p)], [np.log(p)]
    for q in p[p * p <= X]:
        k = 2; v = q * q
        while v <= X:
            logs.append(np.array([k * math.log(q)]))
            lamb.append(np.array([math.log(q)]))
            k += 1; v *= q
    x, L = np.concatenate(logs), np.concatenate(lamb)
    print("primes", p.size, "powers", x.size - p.size, "expected pi(1e8) 5761455", round(time.time() - t0, 1), flush=True)
    R["primes"] = {"X": X, "pi_X": int(p.size), "expected_pi_1e8": 5761455}
    return x, L * np.exp(-x / 2)

def digamma_re(y):
    """Re psi(1/4 + i y): recurrence, then Stirling series."""
    z = 0.25 + 1j * y
    s = np.zeros_like(z)
    for j in range(12):
        s -= 1 / (z + j)
    w = z + 12
    i2 = 1 / w**2
    ser = np.log(w) - 0.5 / w - i2 * (1/12 - i2 * (1/120 - i2 * (1/252 - i2 * (1/240 - i2 * (1/132 - i2 * (691/32760 - i2 / 12))))))
    return (s + ser).real

def trace_prime(c0, h, M, S, x, a_n, nodes, weights):
    """alpha * sum over j<M of Q(F_{c0+jh}), primes side (Weil explicit formula).
    Terms in e^{-c^2/S^2}, c >= 10, S <= 1: < e^{-100}, omitted."""
    al = h / (2 * S * math.sqrt(math.pi))
    c = c0 + h * np.arange(M)
    r = c[:, None] + S * nodes[None, :]
    gamma_t = (S / math.pi) * np.sum(weights[None, :] * digamma_re(r / 2), axis=1)  # (1/2pi) int h Re psi: two translates
    log_pi = -(S / math.sqrt(math.pi)) * math.log(math.pi)
    pole = 4 * np.exp((0.25 - c**2) / S**2) * (np.cos(c / S**2) + 1)
    mask = S**2 * x**2 / 4 < 60
    xx = x[mask]; w = a_n[mask] * np.exp(-S**2 * xx**2 / 4)
    den = np.sin(h * xx / 2)
    num = np.sin(M * h * xx / 2)
    small = np.abs(den) < 1e-9
    kern = np.empty_like(xx)
    kern[~small] = num[~small] / den[~small] * np.cos((c0 + (M - 1) * h / 2) * xx[~small])
    if small.any():
        kern[small] = np.array([np.sum(np.cos(c * v)) for v in xx[small]])
    pr = -2 * (S / math.sqrt(math.pi)) * float(np.sum(w * kern))
    return al * (float(np.sum(gamma_t + log_pi + pole)) + pr)

def t2d(g, x, a_n):
    t0 = time.time()
    nodes, weights = np.polynomial.hermite.hermgauss(48)
    paper = {0.5: 498.25, 0.7: 498.20, 1.0: 498.11}
    out = {}
    for S in (0.5, 0.7, 1.0):
        n = round(40 / (S / 2)); h = 40 / n
        tz, tp, ez, ep, rows = 0.0, 0.0, 0, 0, []
        for w in range(20):
            A = 10 + 40 * w
            c = A + h * np.arange(n)
            z = trace_zero(c, S, h, g)
            p = trace_prime(A, h, n, S, x, a_n, nodes, weights)
            Nw = int(np.sum((g >= A) & (g < A + 40)))
            tz += z; tp += p
            ez += round(z) == Nw; ep += round(p) == Nw
            rows.append([A, Nw, round(z, 4), round(p, 4)])
        out[str(S)] = {"n": n, "h": h, "T_zeros": tz, "T_primes": tp, "deviation": abs(tz - tp), "deviation_from_paper": abs(tp - paper[S]),
                       "paper": paper[S], "exact_windows_zeros": ez, "exact_windows_primes": ep,
                       "max_window_deviation": max(abs(l[2] - l[3]) for l in rows), "windows": rows}
        print("T2d", S, {k: v for k, v in out[str(S)].items() if k != "windows"}, round(time.time() - t0, 1), flush=True)
    ok = all(abs(o["T_zeros"] - 498) < .5 and abs(o["T_primes"] - 498) < .5 and o["deviation"] <= 5e-3 for o in out.values())
    rep = all(o["deviation_from_paper"] <= .05 for o in out.values()) and 16 <= max(o["exact_windows_primes"] for o in out.values()) <= 18
    R["T2d"] = {"results": out, "passed": bool(ok), "reproduces_paper": bool(rep)}

def t2e(g):
    S, h, L, a, A, B = .5, .25, 2.0, 10.0, 10.0, 810.0
    c = a + h * np.arange(int((B - a) / h) + 1)
    c = c[c <= B]
    om = (h / (S * math.sqrt(math.pi))) * np.sum(np.exp(-(g[:, None] - c[None, :]) ** 2 / S**2), axis=1)
    inner = (g >= A + L) & (g <= B - L); ext = (g < A - L) | (g > B + L); edge = ~inner & ~ext
    T = trace_zero(c, S, h, g)
    Rv = T - float(np.sum(om))
    eps = float(eps_full(mp.mpf(S), mp.mpf(h))); tau = float(tau_old(mp.mpf(S), mp.mpf(L)))
    bound = (eps + tau) * inner.sum() + math.e * (1 + eps) * edge.sum() + float(np.sum(np.abs(om[ext]))) + abs(Rv)
    R["T2e"] = {"T": T, "N_int": int(inner.sum()), "N_edge": int(edge.sum()), "|T-N_int|": abs(T - inner.sum()), "bound": bound,
                "max|w-1|_int": float(np.max(np.abs(om[inner] - 1))), "eps+tau": eps + tau, "R": Rv, "passed": bool(abs(T - inner.sum()) <= bound)}
    print("T2e", R["T2e"], flush=True)

def t3(g):
    S = .5; A, B = 10., 810.
    N_ = int(np.sum((g >= A) & (g <= B)))
    a_out = {}
    for r in (.5, 1, 2, 4, 8, 16, 32):
        h = r * S; ma = 0.0; dets = []
        for f in range(16):
            a = A + h * f / 16
            c = a + h * np.arange(int((B - a) / h) + 1)
            c = c[c <= B]
            d = trace_zero(c, S, h, g) - N_
            dets.append(d); ma = max(ma, abs(d))
        a_out[str(r)] = {"h": h, "max_a|T-N|": ma, "dets": [round(x, 4) for x in dets]}
    first = next((float(k) for k, v in a_out.items() if v["max_a|T-N|"] >= .5), None)
    h = 2 * math.pi / math.log(2)
    n0 = math.ceil(10 / h); n1 = math.floor(810 / h)
    c = h * np.arange(n0, n1 + 1)
    Tres = trace_zero(c, S, h, g)
    pred = -2 * math.exp(-math.pi**2 * S**2 / h**2) * 810 * math.log(2) / (2 * math.pi * math.sqrt(2))
    # off-resonance control at roughly the same step
    h2 = h * 1.07
    c2 = h2 * np.arange(math.ceil(10 / h2), math.floor(810 / h2) + 1)
    Toff = trace_zero(c2, S, h2, g)
    mp.mp.dps = 400
    S3 = mp.mpf("0.1"); h3 = S3 / 2; y = mp.mpf("0.49")
    law = mp.exp(-mp.pi**2 * S3**2 / h3**2)
    sup = max(abs(omega_direct(mp.mpc(h3 * j / 64 + 100, y), S3, h3, mp.mpf(0)) - 1) for j in range(64))
    c4 = 10 + (.125) * np.arange(int(800 / .125) + 1)
    T4 = trace_zero(c4, .5, .125, g, pref=1 / (4 * math.sqrt(math.pi)))
    R["T3"] = {"a": a_out, "N": N_, "first_failing_h/S": first,
               "a_passed": bool(a_out["0.5"]["max_a|T-N|"] < .5 and first is not None),
               "b": {"h": h, "T": Tres, "T-N": Tres - N_, "prediction_Landau": pred, "relative_deviation": abs((Tres - N_) - pred) / abs(pred),
                     "control_h*1.07_T-N": Toff - N_, "passed": bool(abs(Tres - N_) >= .5 and abs((Tres - N_) - pred) <= .25 * abs(pred))},
               "c": {"law_exp(-pi^2S^2/h^2)": mp.nstr(law, 4), "u": u, "sup|w-1|": mp.nstr(sup, 4), "eps": mp.nstr(eps_full(S3, h3), 4), "passed": bool(law < u and sup >= 1)},
               "d": {"T": T4, "passed": bool(abs(T4 - 498) >= .5)}}
    print("T3", {k: (v if k != "a" else {q: w["max_a|T-N|"] for q, w in v.items()}) for k, v in R["T3"].items()}, flush=True)

def h_law(S, eta):
    """Closed form (k = +-1), then Newton correction on the full sum."""
    l = mp.log(2 / eta)
    h = 2 * mp.pi * S**2 / (1 + mp.sqrt(1 + 4 * S**2 * l))
    return mp.findroot(lambda v: mp.log(eps_full(S, v)) - mp.log(eta), h, tol=mp.mpf(10) ** -40, verify=False), h

def t4():
    mp.mp.dps = 400
    tiny = mp.mpf(10) ** -30
    cases = []
    def one(S, h, j, name):
        L = (j + mp.mpf(1) / 2) * h - tiny
        x = mp.mpf(0)  # centers at x + h(m + 1/2)
        a = h / 2
        A, B = x - L, x + L
        s = mp.mpf(0)
        for m in range(-j - 1, j + 1):
            c = a + m * h
            if A <= c <= B:
                s += mp.exp(-(x - c) ** 2 / S**2)
        om = h / (S * mp.sqrt(mp.pi)) * s
        d = abs(om - 1)
        e = eps_full(S, h)
        to, tg = tau_old(S, L), tau_gen(S, L, h)
        cases.append({"case": name, "S": mp.nstr(S, 6), "h": mp.nstr(h, 8), "h/S": mp.nstr(h / S, 6), "L": mp.nstr(L, 8), "centers": 2 * j,
                      "|w-1|": mp.nstr(d, 8), "eps": mp.nstr(e, 5), "tau_statement": mp.nstr(to, 8), "tau_h": mp.nstr(tg, 8),
                      "violates_statement": bool(d > e + to), "violates_corrected": bool(d > e + tg),
                      "excess_over_statement": mp.nstr(d - e - to, 4)})
    for S, r, j in [(10, 2.5, 1), (10, 2.5, 2), (10, 1.5, 1), (10, 1, 2), (100, 1, 3), (10, 2.5, 0)]:
        S = mp.mpf(S); one(S, S * mp.mpf(r), j, "free h")
    eta = mp.mpf(2) ** -53
    for S, j in [(10, 8), (10, 7), (30, 8), (100, 8), (4, 8), (3, 8)]:
        S = mp.mpf(S); hS, _ = h_law(S, eta); one(S, hS, j, "law h(S), threshold u")
    R["T4"] = {"case": cases, "statement_false_free_h": any(c["violates_statement"] and c["case"] == "free h" for c in cases),
               "statement_false_law_u": any(c["violates_statement"] and c["case"] != "free h" for c in cases),
               "corrected_violated": any(c["violates_corrected"] for c in cases)}
    for c in cases:
        print(c, flush=True)

def t5(g):
    mp.mp.dps = 60
    Hc = mp.mpf(3000175332800)
    thresholds = {"u": mp.mpf(2) ** -53, "1/(2N), N=498": mp.mpf(1) / 996, "2u log(H/2pi)": 2 * mp.mpf(2) ** -53 * mp.log(Hc / (2 * mp.pi))}
    tab = {}
    for name, eta in thresholds.items():
        l = mp.log(2 / eta)
        Scross = 2 * mp.pi / (4 * mp.pi**2 - l) if l < 4 * mp.pi**2 else None
        row = {"eta": mp.nstr(eta, 5), "limit_S/h_large_S": mp.nstr(mp.sqrt(l) / mp.pi, 6), "S_or_h=S/2": mp.nstr(Scross, 6) if Scross else None, "values": {}}
        for Sv in ("0.05", "0.1", "0.3", "0.5", "1", "3", "10"):
            S = mp.mpf(Sv)
            hS, hf = h_law(S, eta)
            row["values"][Sv] = {"h": mp.nstr(hS, 8), "h/S": mp.nstr(hS / S, 6), "h/(pi S^2)": mp.nstr(hS / (mp.pi * S**2), 5),
                                 "rel_dev_closed_form": mp.nstr(abs(hf - hS) / hS, 3), "eps/eta-1": mp.nstr(eps_full(S, hS) / eta - 1, 3)}
        tab[name] = row
    # S < 1/2: general inequality, real zeros and fictitious zeros, threshold u
    eta = mp.mpf(2) ** -53
    below = {}
    mp.mp.dps = 200
    for Sv in ("0.1", "0.3"):
        S = mp.mpf(Sv); hS, _ = h_law(S, eta); hf = float(hS); Sf = float(S)
        A, B, L = 10.0, 810.0, 1.0
        c = 10.0 + hf * np.arange(int(800 / hf) + 1); c = c[c <= B]
        om = np.zeros(g.size)
        for i in range(0, c.size, 2000):
            om += np.sum(np.exp(-(g[:, None] - c[i:i + 2000][None, :]) ** 2 / Sf**2), axis=1)
        om *= hf / (Sf * math.sqrt(math.pi))
        inner = (g >= A + L) & (g <= B - L); ext = (g < A - L) | (g > B + L); edge = ~inner & ~ext
        e = float(eps_full(S, hS)); t = float(tau_gen(S, mp.mpf(L), hS))
        T = trace_zero(c, Sf, hf, g)
        # fictitious zeros: y = 0.2 and 0.49, several interior x relative to the lattice
        viol = 0; sup = mp.mpf(0)
        hm = hS; a = mp.mpf(10)
        for j in range(24):
            for yv in ("0.2", "0.49"):
                x = 100 + hm * j / 24
                z = mp.mpc(x, mp.mpf(yv))
                nc = int(mp.floor((x - a) / hm))
                d = abs(omega_direct(z, S, hm, a) - 1)  # distant centers: e^{-L^2/S^2} below useful precision, covered by tau
                sup = max(sup, d)
                viol += d > eps_full(S, hm)
        below[Sv] = {"h": hf, "centers": int(c.size), "T": T, "N_int": int(inner.sum()), "N_edge": int(edge.sum()), "|T-N_int|": abs(T - inner.sum()),
                     "max|w-1|_int": float(np.max(np.abs(om[inner] - 1))), "eps+tau_h": e + t,
                     "violation_line": bool(np.max(np.abs(om[inner] - 1)) > max(e + t, 1e-12)),
                     "fictitious_sup|w-1|": mp.nstr(sup, 4), "fictitious_violations": int(viol), "eps": mp.nstr(eps_full(S, hS), 4)}
    # resources: prime cutoff, budget
    Xc = {f"X=1e8, threshold u": float(2 * mp.sqrt(mp.log(1 / eta)) / mp.log(mp.mpf(10) ** 8))}
    R["T5"] = {"table": tab, "S_below_1/2": below, "S_primes_threshold_u": Xc}
    print("T5", json.dumps(below, indent=0), Xc, flush=True)
    for k, v in tab.items():
        print(k, v["eta"], v["limit_S/h_large_S"], v["S_or_h=S/2"], v["values"]["0.5"], flush=True)

def complement_t3():
    """Complement to T3: largest gap near the 500th zero, step sweep, resonance at h = 2 pi / log 2."""
    g = np.array([float(z.imag.mid()) for z in acb.zeta_zeros(1, 560)])
    S = .5

    def trace(c, h):
        d = g[None, :]; c = c[:, None]
        return h / (2 * S * math.sqrt(math.pi)) * 2 * float(np.sum(np.exp(-(d - c) ** 2 / S**2) + np.exp(-(d + c) ** 2 / S**2) + 2 * np.exp(-(d**2 + c**2) / S**2)))

    idx = range(489, 515)
    k = max(idx, key=lambda i: g[i + 1] - g[i])  # g[k], g[k+1]: largest gap
    B = (g[k] + g[k + 1]) / 2
    A = 10.0
    N = int(np.sum((g >= A) & (g <= B)))
    out = {"B": B, "half_gap": (g[k + 1] - g[k]) / 2, "N": N, "sweep": {}}
    for r in (.5, .75, 1, 1.25, 1.5, 2, 3, 4, 8, 16, 32):
        h = r * S; D = []
        for f in range(16):
            a = A + h * f / 16
            c = a + h * np.arange(int((B - a) / h) + 1)
            D.append(trace(c, h) - N)
        el = 2 * sum(math.exp(-math.pi**2 * q**2 * S**2 / h**2) for q in range(1, 400))
        out["sweep"][str(r)] = {"h": h, "max_a|T-N|": max(map(abs, D)), "mean_over_a": float(np.mean(D)), "N*eps_line": N * el}
    h = 2 * math.pi / math.log(2)
    c = h * np.arange(math.ceil(10 / h), math.floor(810 / h) + 1)
    Tr = trace(c, h)
    Nr = int(np.sum((g >= c[0] - h / 2) & (g <= c[-1] + h / 2)))
    total = sum(2 ** (-q / 2) * math.exp(-math.pi**2 * q**2 * S**2 / h**2) for q in range(1, 200))
    pred = lambda T: -2 * (T / (2 * math.pi)) * math.log(2) * total
    out["resonance"] = {"T": Tr, "T-498": Tr - 498, "pred_all_k_T=810": pred(810), "pred_all_k_T=800": pred(800),
                        "rel_dev_810": abs(Tr - 498 - pred(810)) / abs(pred(810)), "rel_dev_800": abs(Tr - 498 - pred(800)) / abs(pred(800)),
                        "pred_k=1_only_T=810": -2 * (810 / (2 * math.pi)) * math.log(2) * 2 ** -.5 * math.exp(-math.pi**2 * S**2 / h**2)}
    rat = {k_: float(v["ratio"]) for k_, v in R["T1"]["ratios"].items()}
    useful = {k_: v for k_, v in rat.items() if float(R["T1"]["ratios"][k_]["eps"]) < 1 and float(R["T1"]["ratios"][k_]["eps"]) > 1e-300}
    out["ratio_sup_over_eps"] = {"min": min(useful.values()), "max": max(useful.values()), "S=0.5,h/S=0.5": rat["S=0.5,h/S=0.5"], "S=1,h/S=0.5": rat["S=1,h/S=0.5"]}
    R["complement_T3"] = out
    print(json.dumps(out, indent=0), flush=True)

if __name__ == "__main__":
    t0 = time.time()
    t2_abc()
    g = zeros()
    t2e(g)
    t3(g)
    t4()
    t5(g)
    dump()
    t1()
    dump()
    x, a_n = prime_powers(10**8)
    t2d(g, x, a_n)
    R["duration_s"] = round(time.time() - t0, 1)
    dump()
    complement_t3()
    dump()
    print("done", R["duration_s"], flush=True)
