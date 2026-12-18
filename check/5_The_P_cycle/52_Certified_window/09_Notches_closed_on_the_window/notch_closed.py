"""Closed notches on the window (paper, section 5.2): delta_closed = S / (2 S0-) for the law of S*.

For each X, S_hat is the root root_E of the law of S* (../11_The_law_of_S_star/law_sx_small.json, law_sx_big.json); the closed
notch is delta_closed_hat = S_hat / (2 S0-), with S0- = 0.5384306982 the certified lower bound of S0(c) on
[H, H + 10]. The certified line uses S* = 0.312235 (certified at X = 10^8, window theorem).
sqrt2logX is sqrt(2 / log X); ratio_at_1e8 is S_hat / sqrt2logX at X = 10^8.
extrapolation_heuristic gives, for delta = 0.2, 0.1, 0.05, the value log10 X at which the heuristic law
S(X) = ratio * sqrt(2 / log X) closes the notch delta (a heuristic, not a certified value).
Writes notch_closed.json next to this script.
"""
import json, math, os

HERE = os.path.dirname(os.path.abspath(__file__))
S0_MINUS = 0.5384306982
S_STAR, X_CERT = 0.312235, 1e8

law = {}
for name in ('law_sx_small.json', 'law_sx_big.json'):
    with open(os.path.join(HERE, '..', '11_The_law_of_S_star', name)) as f:
        law.update({float(k): v for k, v in json.load(f).items()})

rows = []
for X in (1e5, 1e6, 3e6, 1e7, 3e7, 1e8):
    s = law[X]['root_E']
    rows.append(dict(X=X, S_hat=round(s, 5), delta_closed_hat=round(s / (2 * S0_MINUS), 4),
                     sqrt2logX=round(math.sqrt(2 / math.log(X)), 5)))
ratio = law[1e8]['root_E'] / math.sqrt(2 / math.log(1e8))
heur = {}
for d in (0.2, 0.1, 0.05):
    S = 2 * S0_MINUS * d / ratio
    heur[str(d)] = round(2 / S ** 2 / math.log(10), 1)
out = dict(rows=rows, certified=dict(X=X_CERT, S_star=S_STAR, delta_closed=round(S_STAR / (2 * S0_MINUS), 5)),
           ratio_at_1e8=ratio, extrapolation_heuristic=heur)
with open(os.path.join(HERE, 'notch_closed.json'), 'w', newline='\n') as f:
    json.dump(out, f, indent=1)
print(out['certified'], out['extrapolation_heuristic'])
