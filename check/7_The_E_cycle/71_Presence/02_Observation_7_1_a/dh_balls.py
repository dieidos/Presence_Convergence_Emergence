"""R2: sign of Q(G₋) for Davenport–Heilbronn, prime side only, in balls (python-flint).
Usage: python dh_balls.py [X]. Writes dh_balls.json (X = 10⁶) or dh_balls_X.json."""
import json, sys, time
from pathlib import Path
from flint import arb, acb, ctx

ctx.prec = 96
HERE = Path(__file__).resolve().parent
X = int(sys.argv[1]) if len(sys.argv) > 1 else 10**6
PI = arb.pi()
r5 = arb(5).sqrt()
KAPPA = ((10 - 2*r5).sqrt() - 2)/(r5 - 1)
A5 = [arb(0), arb(1), KAPPA, -KAPPA, arb(-1)]
ABS5 = [arb(0), arb(1), KAPPA, KAPPA, arb(1)]
X0 = arb("85.6993484853776")
XC = arb("87.6474763325597")
CASES = [(arb("0.8"), arb("0.68"), "0.8"), (arb("0.93"), arb("0.62"), "0.93"), (arb("1"), arb("0.53"), "1")]   # labels of the cases

t0 = time.time()
# ---------- c(n), n ≤ X: a ∗ c = a·log
logs = [arb(0)] + [arb(n).log() for n in range(1, X + 1)]
c = [arb(0)]*(X + 1)
for n in range(2, X + 1):
    if n % 5:
        c[n] = A5[n % 5]*logs[n]
for m in range(2, X//2 + 1):
    cm = c[m]
    if cm.is_exact() and cm == 0:
        continue
    for k in range(2, X//m + 1):
        r = k % 5
        if r:
            c[k*m] -= A5[r]*cm
print("c(n) done", round(time.time() - t0, 1), "s", flush=True)
idx = [n for n in range(2, X + 1) if not (c[n].is_exact() and c[n] == 0)]
base = {n: c[n]/arb(n).sqrt() for n in idx}

# ---------- tail n > X: Ĉ(σ) [X^σ φ(X) + σ ∫_{log X}^∞ e^{(σ−½)u − S²u²/4} du]
def Fsig(s):
    tot = arb(0)
    for r in range(1, 5):
        tot += ABS5[r]*(acb(s).zeta(acb(arb(r)/5))).real
    return tot*arb(5)**(-s) - 1
def Lsig(s, N=2000):
    tot = sum((arb(n).log()*arb(n)**(-s) for n in range(2, N)), arb(0))
    NN = arb(N)          # log x · x^{−σ} decreases for x ≥ N; sum over n ≥ N ≤ f(N) + ∫_N^∞
    return tot + NN.log()*NN**(-s) + NN**(1 - s)*(NN.log()/(s - 1) + 1/(s - 1)**2)
def tail(S, s):
    F = Fsig(s)
    if not F < 1:
        return None
    Ch = Lsig(s)/(1 - F)
    U = arb(X).log(); a = S*S/4; b = s - arb(1)/2
    phiX = arb(X)**(-arb(1)/2)*(-a*U*U).exp()
    integ = (PI/a).sqrt()/2*(b*b/(4*a)).exp()*(a.sqrt()*(U - b/(2*a))).erfc()
    return Ch*(arb(X)**s*phiX + s*integ)
tails = {}
for S, _, lab in CASES:
    best = None
    for j in range(2, 61):
        s = arb(1) + arb(j)/40
        T = tail(S, s)
        if T is not None and (best is None or T.upper() < best[1].upper()):
            best = (s, T)
    tails[lab] = best
    print("tail", lab, best[0].mid(), best[1].upper(), flush=True)

# ---------- archimedean term
LOG5PI = (arb(5)/PI).log()
def arch(S, cc):
    S = acb(S); cc = acb(cc)
    def f(z, analytic):
        w = acb("0.75") + acb(0, 1)*z/2; w2 = acb("0.75") - acb(0, 1)*z/2
        return (-(z - cc)**2/S**2).exp()*((w.digamma() + w2.digamma())/2 + acb(LOG5PI))
    L = 12*S
    I = acb.integral(f, cc - L, cc + L)
    Sr, Lr, cr = S.real, L.real, cc.real
    K = 7 + LOG5PI.abs_upper() + (1 + 2*cr).log()
    tl = 2*(K*Sr*Sr/(2*Lr) + Sr*Sr)*(-(Lr*Lr)/(Sr*Sr)).exp()       # ∫_{|v|>L} e^{−v²/S²}(K + 2|v|) dv
    val = I.real/(2*PI)
    return val + arb(0, (tl/(2*PI)).upper())

def k(S, cc, T):
    P = arb(0)
    w = {}
    for n in idx:
        P += base[n]*(-S*S*logs[n]**2/4).exp()*(cc*logs[n]).cos()
    pref = S/PI.sqrt()
    return arch(S, cc) - pref*P + arb(0, (pref*T).upper())

rows = []
for S, t, lab in CASES:
    T = tails[lab][1]
    for kind, x in (("pair", X0), ("control", XC)):
        km, kp, k0 = k(S, x - t, T), k(S, x + t, T), k(S, x, T)
        Q = km + kp - 2*(-t*t/(S*S)).exp()*k0
        ok = (Q < 0) if kind == "pair" else (Q > 0)
        rows.append(dict(S=lab, t=float(t.mid()), centre=kind, x=float(x.mid()), Q=Q.str(radius=True), Q_lower=float(Q.lower()), Q_upper=float(Q.upper()),
                         Q_mid=float(Q.mid()), Q_rad=float(Q.rad()), passes=bool(ok),
                         sigma=float(tails[lab][0].mid()), tail_bound=float(T.upper())))
        print(rows[-1], round(time.time() - t0, 1), "s", flush=True)
out = dict(X=X, prec=ctx.prec, kappa=str(KAPPA), rows=rows, seconds=round(time.time() - t0, 1))
(HERE/("dh_balls.json" if X == 10**6 else f"dh_balls_{X}.json")).write_text(
    json.dumps(out, indent=1, ensure_ascii=False), encoding="utf-8")
