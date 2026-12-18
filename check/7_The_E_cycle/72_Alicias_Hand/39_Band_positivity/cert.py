"""Hypotheses S2BGoldenCert and S0At5e8Cert of T15_39 BandPositivity, certified in balls (python-flint/Arb, 128 bits).

  S2BGoldenCert: S^2 B(S) > phi^4/2 = (7 + 3 sqrt 5)/4 for every S in (0, 0.61499].
  S0At5e8Cert:   S0W(5 10^8) <= 0.61499, because Phi(0.61499, 5 10^8) > eta and Phi(., c) is strictly increasing on
                 [1/log c, 6] (Lean: Phi_strictMonoOn_inv_log).
Definitions and the one published input (Nair 1982): ../38_Hand_from_primes/s2b_lib.py.
Usage: python -I -X utf8 cert.py -> results/cert.json
"""
import hashlib, json, sys, time
from pathlib import Path
from flint import arb, ctx
sys.path.insert(0, str(Path(__file__).resolve().parent.parent / '38_Hand_from_primes'))
import s2b_lib as L

ctx.prec = 128
N = 10 ** 7
t0 = time.time()
terms = L.prime_powers(N)
target = (7 + 3 * arb(5).sqrt()) / 4
S_HI = arb(61499) / 100000
out = dict(script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
           lib_sha256=hashlib.sha256(Path(L.__file__).read_bytes()).hexdigest(), bits=ctx.prec, N=N, prime_powers=len(terms))
out['S2BGoldenCert'] = dict(statement='S^2 B(S) > (7 + 3 sqrt 5)/4 for every S in (0, 0.61499]', target=target.str(20),
                            **L.s2b_above(terms, target, arb(43) / 100, S_HI))
c = arb(5) * arb(10) ** 8
v = L.phi_lower(terms, N, S_HI, c); e = L.eta(c)
assert v > e
out['S0At5e8Cert'] = dict(statement='S0W(5e8) <= 0.61499', c='5e8', S='0.61499', Phi_lower=v.str(15), eta=e.str(5),
                          B_tail=L.B_tail(N, S_HI).str(5), holds=True)
out['seconds'] = round(time.time() - t0)
(Path(__file__).resolve().parent / 'results').mkdir(exist_ok=True)
(Path(__file__).resolve().parent / 'results' / 'cert.json').write_text(json.dumps(out, indent=1), encoding='utf8')
print('S2BGoldenCert: holds;', out['S2BGoldenCert']['intervals'], 'intervals, smallest margin', out['S2BGoldenCert']['smallest_margin'])
print('S0At5e8Cert: holds; Phi(0.61499, 5e8) >=', out['S0At5e8Cert']['Phi_lower'])
