"""The same value, going out and coming back (paper, section 3, T16 -> T1). For three tests (width S = 1, nine centres
around t0, the coefficient vector v that makes the planted form most negative), the reading by the primes and the reading
by the zeros of the same quadratic form, in the real world (both computed: weil_matrix_primes, weil_matrix_zeros); then,
for a synthetic planted spectrum (the zeros of zeta plus the quadruplet +/-t0 +/- i d off the line, Re s = 1/2 +/- d,
d = 0.4), the reading by its zeros (computed). The planted spectrum is not that of zeta: the primes are unchanged, and
the same test vector v read by them is true_primes (+0.0427 at t0 = 20.5, against planted_zeros = -0.0985). The Lean
identity primes_to_zeros (AF_17_Topimatics.lean) is stated for ZetaSpectrum.spectrum only; no arithmetic side is
built for the planted spectrum. Values are divided by the largest |eigenvalue| of the real-world zeros matrix.
Inputs: common.py of ../../5_The_P_cycle/53_Returning_readings/01_Corollary_A_prime/ (imported, not copied).
Output: results/compare_two_worlds.json, in this folder.
usage: python compare_two_worlds.py
"""
import json, sys
from pathlib import Path
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / '5_The_P_cycle' / '53_Returning_readings' / '01_Corollary_A_prime'))
from common import np, weil_matrix_primes, weil_matrix_zeros, fake

S, d = 1.0, 0.4
out = dict(S=S, d=d, tests=[])
for t0 in (20.5, 55.0, 100.5):
    C = np.arange(t0 - 2, t0 + 2.01, S / 2)
    Wz, Wp = weil_matrix_zeros(C, S), weil_matrix_primes(C, S)
    sc = float(np.abs(np.linalg.eigvalsh(Wz)).max())
    ev, V = np.linalg.eigh(weil_matrix_zeros(C, S, fake(t0, d)))
    v = V[:, 0]
    row = dict(t0=t0, scale=sc, true_zeros=float(v @ Wz @ v / sc), true_primes=float(v @ Wp @ v / sc), planted_zeros=float(ev[0] / sc))
    row['gap'] = abs(row['true_zeros'] - row['true_primes'])
    out['tests'].append(row)
    print(row)
(HERE / 'results').mkdir(exist_ok=True)
json.dump(out, open(HERE / 'results' / 'compare_two_worlds.json', 'w'), indent=1)
