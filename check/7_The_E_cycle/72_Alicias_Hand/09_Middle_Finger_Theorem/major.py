"""Major theorem (§ 8.3): the negative part O of the other zeros off the line, in double precision.
For a pair ρ₁, 1 − ρ̄₁ of deviation δ at x₁ ∈ [c₀, c₀ + 10]: k_S(x₁) ≥ 2e^{δ²/S²} − O; exclusion if 2e^{δ²/S²} − O > K(S).
- φ_m(d) = max_{0 < δ_i ≤ m} e^{(δ_i² − d²)/S²} max(0, −cos(2dδ_i/S²)): negative part of a zero of deviation ≤ m at distance d.
- Grid (step h_d = h_δ = 10⁻³) and Lipschitz bound per cell: f ≤ max(corners) + Lip·(h_d + h_δ)/2,
  Lip = e^{(δ_max² − d_min²)/S²}·2(d_max + δ_max)/S² (|∂f/∂d|, |∂f/∂δ| ≤ e^{…}(2d + 2δ)/S², |−cos|' ≤ 2δ/S² or 2d/S²);
  a cell where 2d_max δ_max/S² ≤ π/2 has f ≡ 0 (positive cosine) and gets 0;
  φ̃ = decreasing majorant (max of the cells to the right).
- Trudgian counting as in the Hand Theorem: on [y₀, y₁] and per side, Σ φ̃ ≤ (2E + 1)φ̃(y₀) + D∫_{y₀}^{y₁} φ̃
  (upper Riemann sum); E = E(T), D = log(T/2π)/2π + 1/T, T = c₀ + 36; two pieces [y₀, L] and [L, 20], L = 5, two sides.
- Beyond 20: R ≤ Σ_k 4(log 2c + log(1 + k) + 8) e^{(1/4 − (20 + k)²)/S²} (unit slices, conjugates included), in log.
(Sep) r: no other zero off the line at distance < r; m = ½ everywhere.   (Gap) Δ: at distance < L, deviation ≤ δ − Δ; beyond, m = ½.
Module imported by major_run.py; nothing runs on its own.
"""
import math, numpy as np
HD = 1e-3; HDL = 1e-3; DMAX = 20.0; L = 5.0
A_T, B_T, E_T = 0.112, 0.278, 2.510

def ED(c0):
    T = c0 + 36.0; return A_T * math.log(T) + B_T * math.log(math.log(T)) + E_T, math.log(T / (2 * math.pi)) / (2 * math.pi) + 1 / T

def f(dl, d, S): return np.exp((dl * dl - d * d) / S**2) * np.maximum(0.0, -np.cos(2 * d * dl / S**2))

class Phi:
    """Cell bounds U[k, j] (δ-cell k, d-cell j), accumulated in δ: φ̂_m(cell j) for m = (k+1)·h_δ."""
    def __init__(self, S):
        self.S = S; nd = int(round(DMAX / HD)); nl = int(round(0.5 / HDL))
        d = np.arange(nd + 1) * HD; dl = np.arange(nl + 1) * HDL; self.d = d
        F = f(dl[:, None], d[None, :], S)                                    # corners
        corner = np.maximum(np.maximum(F[:-1, :-1], F[1:, :-1]), np.maximum(F[:-1, 1:], F[1:, 1:]))
        lip = np.exp((dl[1:, None]**2 - d[None, :-1]**2) / S**2) * 2 * (d[None, 1:] + dl[1:, None]) / S**2
        U = corner + lip * (HD + HDL) / 2
        U[2 * dl[1:, None] * d[None, 1:] / S**2 <= math.pi / 2] = 0.0         # cos(2dδ/S²) ≥ 0 on the whole cell: f ≡ 0
        self.Ucum = np.maximum.accumulate(U, axis=0)                          # max over δ_i ≤ m
    def tilde(self, m):
        """φ̃_m on the d-cells: decreasing majorant (max of the cells j' ≥ j); m rounded up to the grid."""
        k = min(int(math.ceil(m / HDL - 1e-9)), self.Ucum.shape[0]) - 1
        row = self.Ucum[max(k, 0)]; return np.maximum.accumulate(row[::-1])[::-1]
    def piece(self, m, y0, y1, E, D):
        """(2E + 1)φ̃(y₀) + D∫_{y₀}^{y₁} φ̃, per side."""
        t = self.tilde(m); j0 = int(math.floor(y0 / HD + 1e-9)); j1 = int(math.ceil(y1 / HD - 1e-9))
        return (2 * E + 1) * t[j0] + D * HD * t[j0:j1].sum()

def R_tail(S, c):
    """Zeros at distance ≥ 20 (both signs of the ordinate): formula of the Hand Theorem; returned as (mantissa, log)."""
    q = -40 / S**2; base = (0.25 - 400) / S**2
    logR = math.log(4) + base + math.log((math.log(2 * c) + 8) / (1 - math.exp(q)) + math.exp(q) / (1 - math.exp(q))**2)
    return math.exp(logR), logR

def O_sep(ph, r, E, D, c):
    return 2 * (ph.piece(0.5, r, max(r, L), E, D) + ph.piece(0.5, max(r, L), DMAX, E, D)) + R_tail(ph.S, c)[0]

def O_gap(ph, m_near, E, D, c):
    return 2 * (ph.piece(m_near, 0.0, L, E, D) + ph.piece(0.5, L, DMAX, E, D)) + R_tail(ph.S, c)[0]

def check_lipschitz(phs, n, seed=1):
    """Draws (S, m, δ_i ≤ m, d): f(δ_i, d) ≤ φ̂ of its cell and ≤ φ̃_m(d). Returns (draws, violations, worst ratio)."""
    rng = np.random.default_rng(seed); viol = 0; worst = 0.0; per = n // len(phs)
    for ph in phs:
        m = rng.uniform(0.01, 0.5, per); dl = rng.uniform(0, 1, per) * m; d = rng.uniform(0, DMAX, per)
        val = f(dl, d, ph.S); jd = np.minimum((d / HD).astype(int), len(ph.d) - 2)
        k = np.minimum(np.ceil(m / HDL - 1e-9).astype(int), ph.Ucum.shape[0]) - 1
        bound = ph.Ucum[k, jd]
        viol += int((val > bound).sum()); r = val / np.maximum(bound, 1e-300); worst = max(worst, float(r.max()))
    return per * len(phs), viol, worst

# --- Variant "specification algorithm" (rewritten from a written specification, for comparison only) ---
# φ_m on a grid of 600 deviations + Lipschitz h(2m + 2d)/S²·e^{(m² − d²)/S²}; decreasing envelope on 1500 points of [y₀, y₁]
# with a second Lipschitz term in d; a single piece per interval; unit slices beyond 20; conjugates 40e^{(1/4 − 4T²)/S²}.
def _phi_spec(d, S, m, nd=600):
    if math.pi * S * S / (4 * max(d, 1e-300)) >= m: return 0.0
    x = m * np.arange(1, nd + 1) / nd
    v = float((np.exp((x * x - d * d) / S**2) * np.maximum(0, -np.cos(2 * d * x / S**2))).max())
    return v + m / nd * (2 * m + 2 * d) / S**2 * math.exp((m * m - d * d) / S**2)

def _env_spec(S, m, y0, y1, n=1500):
    st = (y1 - y0) / (n - 1); ph = []
    for i in range(n):
        y = y0 + st * i; p = _phi_spec(y, S, m)
        ph.append(p + st * ((2 * y + 2 * m) / S**2 + 2 * m / S**2) * math.exp((m * m - y * y) / S**2) if p > 0 else p)
    ph = np.maximum(np.maximum.accumulate(np.array(ph)[::-1])[::-1], math.exp((m * m - y1 * y1) / S**2))
    return ph[0], float(ph[:-1].sum() * st)

def O_spec(S, T, r, m_near):
    T2 = T + 25.0; E, D = ED(T2 - 36.0); tot = 0.0      # ED(c0) takes T = c0 + 36; here T2 = T + L + 20
    if r < L: e0, it = _env_spec(S, m_near, r, L); tot += (2 * E + 1) * e0 + D * it
    f0, fi = _env_spec(S, 0.5, L, DMAX); tot += (2 * E + 1) * f0 + D * fi
    for k in range(200):
        y = 20.0 + k; Ek, Dk = ED(T + y + 1 - 36.0); tot += (Dk + 2 * Ek + 1) * math.exp((0.25 - y * y) / S**2)
    return 2 * tot + 40 * math.exp(max((0.25 - 4 * T * T) / S**2, -745))
