"""Point 2, in balls, through lib_overnight (frozen copy kept in t4/). One case: T a weight form, form = free (two centres, B-tilde) or alone (S_0^+, full B, t of the pilot).
  cert_main.py T a weight form -> overnight/m_T_a_weight_form.json (next to this file), from case_T_a_weight.json of pilot_main.py"""
import os as _os, sys as _sys; _sys.path.insert(0, _os.path.dirname(_os.path.abspath(__file__)))   # sibling modules, also under python -I
import json, sys, time
from pathlib import Path
from flint import arb, ctx
import lib_overnight as N
HERE = Path(__file__).parent


def head(S, t):
    f = HERE / 'overnight' / f'head_{S}_{t}.json'
    if f.exists():
        d = json.loads(f.read_text()); ctx.prec = 256; return arb(d['h']), arb(d['psi'])
    h, psi = N.head_z(S, t); (HERE / 'overnight').mkdir(exist_ok=True)
    f.write_text(json.dumps(dict(h=h.str(60), psi=psi.str(60)))); ctx.prec = 256
    return arb(h.str(60)), arb(psi.str(60))


if __name__ == '__main__':
    T, a, weight, form = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[4]
    d = json.load(open(HERE / f'case_{T}_{a}_{weight}.json')); T0 = N.H if T == 'H' else 10 ** int(T[2:]); ml = [12, 14]
    if form == 'free':
        S, t = d['free']['S'], d['free']['t']; h, psi = head(S, t)
    else:
        S, t = d['S1'], d['centre_alone']['t']; h, psi = head(S, 0.)
    name = f'm_{T}_{a}_{weight}_{form}'
    N.certify(name, S, t, float(a), h, psi, T0, 0, weight, ml, True, dict(form=form))
    print('END', name, flush=True)
