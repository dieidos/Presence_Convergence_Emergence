"""Certification in balls. python b_cert.py S X CONFIG [art] [fake]
CONFIG: R1 (centres of the article), R2 (single window), R3:d (windows by the margin, separation d), U (the 385 wheels in one window).
art: tail of cert_rt2.py (without -psi_low f). fake: adds the negative control of the planted false zero.
Writes cert_<S>_<X>_<CONFIG>[_art].json."""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import sys, json, time
from b_lib import *

S = float(sys.argv[1]); X = int(float(sys.argv[2])); CONF = sys.argv[3]
ART = 'art' in sys.argv[4:]; FAKE = 'fake' in sys.argv[4:]
t0 = time.time()
blocks = json.load(open(os.path.join(CERT, 'weil_blocks385.json'), encoding='utf-8'))
T = 800
# the zeros used by the cross-check: check/data/gammas.npy
GZ = np.load(os.path.join(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__)))))), 'data', 'gammas.npy'))


def lam(M):
    return float(np.linalg.eigvalsh(M)[0])


if CONF == 'R1':
    wins = [w['centres'] for w in blocks['windows']]
elif CONF == 'U':      # the 385 wheels of the article, in a single window
    wins = [sorted(c for w in blocks['windows'] for c in w['centres'])]
elif CONF == 'R2':
    wins = [gram_mids(T).tolist()]
elif CONF.startswith('R3:'):
    d = float(CONF[3:]); MIDS = gram_mids(T).tolist(); fl = Float(S, X); wins = []; i = 0
    B3 = Ball(S, X, sharp=not ART)
    while i < len(MIDS):
        C = [MIDS[i]]; j = i + 1
        while j < len(MIDS):
            C2 = C + [MIDS[j]]
            if lam(fl.W(C2)) - fl.radius_norm(C2) > 0:
                C = C2; j += 1
            else:
                break
        while len(C) > 1 and not chol_ok(B3.W(C), 0.0):      # the extension in floats proposes; the Cholesky in balls decides
            C = C[:-1]; j -= 1
        wins.append(C)
        while j < len(MIDS) and MIDS[j] - C[-1] < d: j += 1
        i = j
    print('R3', len(wins), 'windows', sum(map(len, wins)), 'wheels', flush=True)
else:
    raise SystemExit('config')

B = Ball(S, X, sharp=not ART)
print('init', round(time.time() - t0), 'TAIL', B.TAIL.str(6), flush=True)
out = []; Ms = []
for C in wins:
    M = B.W(C); mu, l, rad = mu_proved(M); Ms.append(M)
    F_ = np.exp(-np.subtract.outer(np.asarray(C), GZ) ** 2 / (2 * S * S)); lz = float(np.linalg.eigvalsh(2 * F_ @ F_.T)[0])   # cross-check, outside the certificate
    out.append(dict(start=C[0], end=C[-1], wheels=len(C), mu=mu, lam_centre=l, lam_zeros=lz, max_radius=rad, t=round(time.time() - t0)))
    print(out[-1], flush=True)
cross = [0.0] * len(wins)
for i in range(len(wins)):
    for j in range(i + 1, len(wins)):
        c = cross_norm(wins[i], wins[j], S); cross[i] += c; cross[j] += c
margins = [o['mu'] - c for o, c in zip(out, cross)]
mu_c = min(margins); w = int(np.argmin(margins))
sep = min(wins[i + 1][0] - wins[i][-1] for i in range(len(wins) - 1)) if len(wins) > 1 else None
res = dict(S=S, X=X, config=CONF, tail='cert_rt2' if ART else 'with -psi f', TAIL=B.TAIL.str(10), wheels=sum(map(len, wins)), windows=out, max_cross=max(cross), separation_min=sep,
           mu_c=mu_c, passed=bool(mu_c > 0), weakest=out[w], seconds=round(time.time() - t0))


# --- planted false zero: term that the pair x0 +- i*delta and its mirror would produce
def planted(C, x0, delta):
    Sa = arb(S); z = acb(arb(x0), arb(delta))

    def g(w_): return (-(w_ * w_) / (2 * Sa * Sa)).exp()
    F = [g(z - arb(c)) + g(z + arb(c)) for c in C]
    return [[4 * (F[i] * F[j]).real for j in range(len(C))] for i in range(len(C))]


def test_fake(M, C, x0, delta):
    P = planted(C, x0, delta); W2 = [[M[i][j] + P[i][j] for j in range(len(C))] for i in range(len(C))]
    F = np.array([[float(x.mid()) for x in row] for row in W2])
    vals, vecs = np.linalg.eigh(F); v = vecs[:, 0]
    q = arb(0)
    for i in range(len(C)):
        for j in range(len(C)):
            q += arb(float(v[i])) * W2[i][j] * arb(float(v[j]))
    return dict(delta=delta, x0=x0, lam_centre=float(vals[0]), vWv=q.str(6), certified_negative=bool(q < 0), cholesky_0=chol_ok(W2, 0.0))


if FAKE:
    order = np.argsort([o['mu'] for o in out])
    picks = [int(order[0])] + ([int(order[-1])] if len(out) > 1 else [])
    F = []
    for p_ in picks:
        C = wins[p_]; M = Ms[p_]
        if len(C) < 2: continue
        x0c = (C[0] + C[-1]) / 2
        vec = np.linalg.eigh(np.array([[float(x.mid()) for x in row] for row in M]))[1][:, 0]
        x0v = C[int(np.argmax(np.abs(vec)))]
        # position labels: 'centre' = centre of the window, 'weak vector' = largest entry of the weakest eigenvector
        for x0, label in ((x0c, 'centre'), (x0v, 'weak vector')):
            r45 = test_fake(M, C, x0, 0.45); r0 = test_fake(M, C, x0, 0.0)
            # smallest detected delta, dyadic, step 2^-8; bisection if detected at delta = 1/2 - step
            lo, hi = 0.0, 0.5 - 2.0 ** -8
            det_hi = test_fake(M, C, x0, hi)['certified_negative']
            if det_hi:
                while hi - lo > 2.0 ** -8:
                    mid = (lo + hi) / 2
                    if test_fake(M, C, x0, mid)['certified_negative']: hi = mid
                    else: lo = mid
            F.append(dict(window=[C[0], C[-1]], position=label, delta_045=r45, delta_0=r0, delta_min_detected=hi if det_hi else None))
            print(F[-1], flush=True)
    res['fake_zero'] = F
name = f'cert_{S}_{X}_{CONF.replace(":", "")}' + ('_art' if ART else '') + '.json'
json.dump(res, open(os.path.join(HERE, name), 'w'), indent=1)
print({k: res[k] for k in ('S', 'X', 'config', 'TAIL', 'wheels', 'max_cross', 'separation_min', 'mu_c', 'passed', 'seconds')}, res['weakest'], flush=True)
