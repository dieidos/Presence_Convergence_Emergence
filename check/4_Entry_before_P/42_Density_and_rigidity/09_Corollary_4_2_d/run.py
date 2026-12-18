# ±1 dichotomy: numerics. Zero side (W, Gamma) and prime side W, planted pair.
import os, sys, json, numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)  # prime_side.py
import prime_side as ps
G0 = np.load(os.path.join(HERE, '..', '..', '..', 'data', 'gammas.npy'))
WIN = json.load(open(os.path.join(HERE, '..', '..', '..', 'data', 'weil_windows_zeros.json')))

def world(x0=None, d=0.0):
    z = G0.astype(complex)
    if x0 is not None:
        i = np.argmin(abs(G0 - x0)); z = np.concatenate([np.delete(z, i), [G0[i] + 1j*d, G0[i] - 1j*d]])
    return np.concatenate([z, -z])

def Amat(z, S, cs): return np.exp(-(z[:, None] - cs[None, :])**2/(2*S*S))

def Wprime(S, cs):
    ck, cl = np.meshgrid(cs, cs, indexing='ij')
    m = (ck + cl)/2; u, inv = np.unique(np.round(m, 12), return_inverse=True)
    kv = ps.k(S, u)[inv].reshape(m.shape)
    return np.exp(-(ck - cl)**2/(4*S*S))*kv

def pencil(W, Gr, tol=1e-11):
    w, U = np.linalg.eigh(Gr); keep = w > tol*w.max()
    B = U[:, keep]/np.sqrt(w[keep]); Mc = B.T @ W @ B
    return np.linalg.eigvalsh((Mc + Mc.T)/2), int(keep.sum())

def eps_resolved(A, z, lo, hi, L, tol=1e-11):
    # Z0 = zeros with Re in [lo-L, hi+L]; U' = complement of ker(A0) inside range; eps' = max tail fraction on U'
    inside = (z.real > lo - L) & (z.real < hi + L)
    A0, A1 = A[inside], A[~inside]
    Gr = (A.conj().T @ A).real; T1 = (A1.conj().T @ A1).real; G0m = (A0.conj().T @ A0).real
    w, U = np.linalg.eigh(Gr); keep = w > tol*w.max(); B = U[:, keep]/np.sqrt(w[keep])
    g0 = B.T @ G0m @ B; a, V = np.linalg.eigh((g0 + g0.T)/2)
    good = a > 0.5                       # directions mostly carried by Z0
    Vp = V[:, good]; t = Vp.T @ (B.T @ T1 @ B) @ Vp
    epsp = np.linalg.eigvalsh((t + t.T)/2).max() if good.sum() else np.nan
    return epsp, int(good.sum()), int(inside.sum())

out = {'global': [], 'local': []}
wins = [WIN[i] for i in (3, 9, 16)]
for wd in wins:
    lo, hi = wd['window']; zs = np.array(wd['zeros']); x0 = zs[len(zs)//2]
    for S in (0.5, 1.0):
        for d in (0.0, 0.02, 0.05, 0.1, 0.3):
            z = world(None if d == 0 else x0, d)
            for h_over_S in (2.0, 1.5, 1.0, 0.75, 0.5, 0.35, 0.25, 0.125):
                cs = np.arange(lo, hi + 1e-9, h_over_S*S)
                A = Amat(z, S, cs)
                Wz = (A.T @ A).real; Gr = (A.conj().T @ A).real
                ev, rk = pencil(Wz, Gr)
                # prime side W for the planted world = Wprime(true) - true zero contribution + planted contribution
                Wp = Wprime(S, cs)
                if d > 0:
                    zt = world(None, 0); At = Amat(zt, S, cs)
                    Wp = Wp - (At.T @ At).real + Wz
                    noise = np.abs(Wprime(S, cs) - (At.T @ At).real).max()
                else:
                    noise = np.abs(Wp - Wz).max()
                lw = np.linalg.eigvalsh(Wp); lwz = np.linalg.eigvalsh(Wz)
                epsp, ngood, n0 = eps_resolved(A, z, lo, hi, 3*S)
                rec = dict(T=lo, S=S, d=d, h=h_over_S, n=len(cs), rank=rk, lam_min=float(ev.min()),
                           n_le_m09=int((ev < -0.9).sum()), n_ge_09=int((ev > 0.9).sum()),
                           eps_res=float(epsp), dimU0=ngood, Z0=n0,
                           Wz_min=float(lwz.min()), Wp_min=float(lw.min()), Wp_max=float(lw.max()), noise=float(noise),
                           Wp_negidx=int((lw < -10*noise).sum()))
                out['global'].append(rec)
                print(rec, flush=True)
    # local family: m translates around x0 at spacing h (tight terms)
    for S in (0.5, 1.0):
        for d in (0.02, 0.05, 0.1, 0.3):
            z = world(x0, d)
            for m in (3, 5, 7, 9, 13):
                for hs in (1.0, 0.5, 0.25, 0.1, 0.05):
                    cs = x0 + hs*S*(np.arange(m) - (m - 1)/2)
                    A = Amat(z, S, cs); ev, rk = pencil((A.T @ A).real, (A.conj().T @ A).real)
                    out['local'].append(dict(T=lo, S=S, d=d, m=m, h=hs, rank=rk, lam_min=float(ev.min())))
json.dump(out, open(os.path.join(HERE, 'run.json'), 'w'), indent=0)
