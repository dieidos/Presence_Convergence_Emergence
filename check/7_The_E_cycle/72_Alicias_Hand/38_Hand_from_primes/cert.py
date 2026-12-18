"""Hypotheses S2BCert and S0At1000Cert of T15_38 HandFromPrimes, certified in balls (python-flint/Arb, 128 bits).

  S2BCert:      S^2 B(S) > 2 for every S in (0, 29/10].
  S0At1000Cert: S0W(10^3) <= 21/20, because Phi(21/20, 10^3) > eta_(10^3) and Phi(., c) is strictly increasing on
                [1/log c, 6] (Lean: Phi_strictMonoOn_inv_log).
Definitions and the one published input (Nair 1982): s2b_lib.py. Usage: python -I -X utf8 cert.py -> results/cert.json
"""
import hashlib, json, sys, time
from pathlib import Path
from flint import arb, ctx
sys.path.insert(0, str(Path(__file__).resolve().parent))
import s2b_lib as L

ctx.prec = 128
N = 10 ** 6
t0 = time.time()
terms = L.prime_powers(N)
out = dict(script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           lib_sha256=hashlib.sha256(Path(L.__file__).read_bytes()).hexdigest(), bits=ctx.prec, N=N, prime_powers=len(terms))
out['S2BCert'] = dict(statement='S^2 B(S) > 2 for every S in (0, 29/10]',
                      **L.s2b_above(terms, arb(2), arb(1) / 2, arb(29) / 10))
c = arb(1000); S = arb(21) / 20
v = L.phi_lower(terms, N, S, c); e = L.eta(c)
assert v > e
out['S0At1000Cert'] = dict(statement='S0W(10^3) <= 21/20', c='1000', S='21/20', Phi_lower=v.str(15), eta=e.str(5),
                           B_tail=L.B_tail(N, S).str(5), holds=True)
out['seconds'] = round(time.time() - t0)
(Path(__file__).resolve().parent / 'results').mkdir(exist_ok=True)
(Path(__file__).resolve().parent / 'results' / 'cert.json').write_text(json.dumps(out, indent=1), encoding='utf8')
print('S2BCert: holds;', out['S2BCert']['intervals'], 'intervals, smallest margin', out['S2BCert']['smallest_margin'])
print('S0At1000Cert: holds; Phi(21/20, 1000) >=', out['S0At1000Cert']['Phi_lower'])
