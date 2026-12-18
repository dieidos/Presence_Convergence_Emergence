"""Collective Hand: independent Arb bounds and an analytic prime-side upper K.

Run: python cluster_hand.py
Dependency: python-flint.
No archived prime-side certificate is rerun.
The K=4 table is conditional; the analytic K=21 / K=36 corollaries are not.
"""
from pathlib import Path
import sys
import json
import math
import random
from fractions import Fraction

from flint import arb, ctx

ctx.prec = 192


def up(x):
    return arb(x.upper())


def max_upper(a, b):
    a, b = up(a), up(b)
    assert a.is_exact() and b.is_exact()
    return a if a > b else b


def constants(Stext, cells=4096):
    S, m = arb(Stext), arb('0.5')
    H, R = arb(3000175332800), arb(20)
    Tmax = H + 10 + R
    # Rosser's classical bound for |S(t)|, used conservatively with 0.2/t.
    E = arb('0.137') * Tmax.log() + arb('0.443') * Tmax.log().log() + arb('1.588')
    B = 2 * (E + arb('0.2') / (H - R))
    density = (Tmax / (2 * arb.pi())).log() / (2 * arb.pi())
    a = arb.pi() * S**2 / (4 * m)
    b = 2 * a
    step = (b - a) / cells
    # For a<=d<=b the maximal negative contribution over 0<=delta<=m
    # is attained at delta=m. Beyond b use the Gaussian amplitude.
    us = []
    for j in range(cells):
        lo, hi = a + j * step, a + (j + 1) * step
        interval = arb(((lo + hi) / 2).mid(), up((hi - lo) / 2 + lo.rad() + hi.rad()))
        negcos = max_upper(arb(0), -(2 * interval * m / S**2).cos())
        us.append(up(((m**2 - lo**2) / S**2).exp() * negcos))
    tail_at_b = up(((m**2 - b**2) / S**2).exp())
    current = tail_at_b
    envelope = [None] * cells
    for j in reversed(range(cells)):
        current = max_upper(current, us[j])
        envelope[j] = current
    M = envelope[0]
    # J bounds integral_0^infty h. h is constant M on [0,a], stepwise
    # decreasing on [a,b], and Gaussian on [b,infty).
    J = a * M + step * sum(envelope, arb(0))
    J += (m**2 / S**2).exp() * S * arb.pi().sqrt() / 2 * (b / S).erfc()
    # Very coarse global tail, using N(T)<=T^2 for T>=H.
    q = (-2 * R / S**2).exp()
    tail = 2 * (H + 10 + R + 1)**2 * ((m**2 - R**2) / S**2).exp() * (1 + q) / (1 - q)**3
    return dict(S=S, m=m, B=B, density=density, a=a, b=b, M=M,
                J=up(J), tail=up(tail), cells=cells, envelope=envelope)


def core_lower(c, delta, radius):
    S, m = c['S'], c['m']
    d, r = arb(delta), arb(radius)
    assert r < c['a'] and d > 0 and d <= m
    return ((d**2 - r**2) / S**2).exp() * (2 * r * m / S**2).cos()


def margin(c, n, delta, radius, K='4'):
    A = core_lower(c, delta, radius)
    # Use the exact upper envelope M; its coefficient may be negative.
    # Therefore never replace M by an upper estimate of a different envelope.
    return 2 * n * A - (c['B'] - 2 * n) * c['M'] - 2 * c['density'] * c['J'] - c['tail'] - arb(K)


def analytic_upper(c):
    """Coarse independent explicit-formula bound, no archived prime computation.

    Uses psi(x)<1.03883*x (Rosser--Schoenfeld 1962, Thm 12) and
    Re digamma(1/4+it/2)<=log(1+|t|)+4/3, proved in the note.
    """
    S, H = c['S'], arb(3000175332800)
    I = arb.pi().sqrt()/S * (1/(4*S*S)).exp() * (-1/(2*S)).erfc()
    prime_abs = arb('1.03883') * (1+I)
    arch = (1+H+10).log() + arb(4)/3 + S/(arb.pi().sqrt()*(1+H))
    poles = 2*((arb('0.25')-H*H)/(S*S)).exp()
    K = S/(2*arb.pi().sqrt())*(arch+2*prime_abs)+poles
    return dict(prime_abs=prime_abs, arch=arch, K=K)


def anchored_margin(c, n, delta, radius, umax='0.15', K='4'):
    """Uses the exact published count N(H) and RH below H.

    Assumes r <= c-H <= umax < a, and every selected ordinate >H.
    Thus only the right side can have negative terms within distance R.
    """
    H, NH = arb(3000175332800), arb(12363153437138)
    u = arb(umax)
    assert arb(radius) <= u and u < c['a']
    N0 = H/(2*arb.pi())*((H/(2*arb.pi())).log()-1)+arb(7)/8
    # B/2 already includes a conservative theta remainder at H-R.
    Banchor = N0-NH+c['B']/2+c['density']*u
    return 2*n*core_lower(c,delta,radius)-(Banchor-2*n)*c['M']-c['density']*c['J']-c['tail']-arb(K)


def envelope_at_lower_distance(c, d):
    """Upper bound on h(d), using a lower endpoint for the distance."""
    dl = arb(d.lower())
    if not dl > c['a']:
        return c['M']
    if dl >= c['b']:
        return up(((c['m']**2-dl**2)/c['S']**2).exp())
    index = int(((dl-c['a'])/(c['b']-c['a'])*c['cells']).lower().floor().fmpz())
    return c['envelope'][max(0,min(index,c['cells']-1))]


def anchored_integer_margin(c,n,delta,radius,umax='0.02',K='21'):
    """Pack remaining OFF-LINE PAIRS subject to the anchored counting bound.

    The jth remaining negative pair has d_j >= (2n+2j-Banchor)/D.
    Sum its upper contribution using h(d_j). Multiplicities are repeated pairs.
    """
    H, NH = arb(3000175332800), arb(12363153437138)
    u=arb(umax)
    assert Fraction(radius)<=Fraction(umax) and u<c['a']
    N0=H/(2*arb.pi())*((H/(2*arb.pi())).log()-1)+arb(7)/8
    Ba=N0-NH+c['B']/2+c['density']*u
    assert 2*n+200 > Ba+20*c['density']
    budget=arb(0)
    for j in range(1,101):
        d=(2*n+2*j-Ba)/c['density']
        budget+=2*envelope_at_lower_distance(c,d)
    return 2*n*core_lower(c,delta,radius)-budget-c['tail']-arb(K)


def table(c, K='4'):
    rows = []
    for r in ['0', '0.02', '0.05', '0.10', '0.15']:
        for delta in ['0.20', '0.30', '0.40', '0.45', '0.49']:
            # Counting alone permits at most this many selected pairs.
            cap = int(((c['B'] + 2 * c['density'] * arb(r)) / 2).upper().floor().fmpz())
            n = next(n for n in range(1, 100) if margin(c, n, delta, r, K) > 0)
            rows.append(dict(radius=r, delta_min=delta, pairs_excluded_from=n,
                             pair_cap_from_count=cap, nonvacuous=n <= cap,
                             margin=str(margin(c, n, delta, r, K)),
                             previous_margin=str(margin(c, n-1, delta, r, K))))
    return rows


def controls(c, trials=50000):
    rng = random.Random(20261103)
    S, m, a, b = [float(c[k]) for k in ['S', 'm', 'a', 'b']]
    env = [float(v) for v in c['envelope']]
    bad = 0
    for _ in range(trials):
        d = rng.random() * 2
        delta = rng.random() * m
        v = math.exp((delta**2-d**2)/S**2) * max(0, -math.cos(2*d*delta/S**2))
        if d < a:
            bound = 0.0
        elif d < b:
            bound = env[min(int((d-a)/(b-a)*len(env)), len(env)-1)]
        else:
            bound = math.exp((m*m-d*d)/S**2)
        bad += v > bound * (1 + 1e-12) + 1e-15
    assert bad == 0
    # Positive core: arbitrary collisions, deviations and multiplicities allowed.
    core_bad = 0
    for _ in range(trials):
        r, delta0 = rng.uniform(0, a*.99), rng.uniform(.01, m)
        x, delta = rng.uniform(-r,r), rng.uniform(delta0,m)
        val = math.exp((delta*delta-x*x)/S**2)*math.cos(2*x*delta/S**2)
        lower = math.exp((delta0*delta0-r*r)/S**2)*math.cos(2*r*m/S**2)
        core_bad += val < lower - 1e-12
    assert core_bad == 0
    # Finite adversarial worlds satisfying the SAME centered counting envelope.
    # Other pairs may occur inside the core radius: no empty annulus is imposed.
    # Coordinates are offsets, avoiding precision loss at height H.
    B, density, M, J = [float(c[k]) for k in ['B','density','M','J']]
    world_bad, min_slack = 0, float('inf')
    worlds = 5000
    for trial in range(worlds):
        n = rng.randint(1, 7)
        r, delta0 = rng.uniform(0, a*.9), rng.uniform(.05, m)
        core = [(rng.uniform(-r,r), rng.uniform(delta0,m)) for _ in range(n)]
        others, last = [], 0.0
        for j in range(1, 25):
            required = max(0.0, (2*n+2*j-B)/(2*density))
            last = max(last, required) + rng.uniform(0, .025)
            others.append((last*rng.choice([-1,1]), rng.uniform(0,m)))
        points = sorted(abs(x) for x, _ in core+others)
        assert all(2*(j+1) <= B+2*density*x+1e-10 for j,x in enumerate(points))
        val = sum(2*math.exp((d*d-x*x)/S**2)*math.cos(2*x*d/S**2) for x,d in core+others)
        A = math.exp((delta0*delta0-r*r)/S**2)*math.cos(2*r*m/S**2)
        lower = 2*n*A-(B-2*n)*M-2*density*J
        min_slack = min(min_slack, val-lower)
        world_bad += val < lower - 1e-10
    assert world_bad == 0
    return dict(seed=20261103, negative_envelope_draws=trials,
                core_lower_draws=trials, violations=bad+core_bad,
                finite_worlds=worlds, finite_world_violations=world_bad,
                finite_world_minimum_slack=min_slack,
                scope='Sanity checks only; the inequalities are proved in the note.')


def main():
    results = dict(status='The K=4 table is conditional on archived input. The K=21 table uses an independent analytic upper bound at S=0.34.',
                   K='4', window='[3000175332800,3000175332810]',
                   count_source='Rosser bound as reported in Trudgian arXiv:1208.5846v2 Table 1; theta remainder (2.5)',
                   precision_bits=ctx.prec, widths=[])
    for S in ['0.33', '0.34']:
        c = constants(S)
        keys = ['S','m','B','density','a','b','M','J','tail']
        row = {k:str(c[k]) for k in keys}
        row.update(cells=c['cells'], rows=table(c), controls=controls(c))
        results['widths'].append(row)
        print('S=',S,'M=',c['M'],'J=',c['J'],flush=True)
        for t in row['rows']:
            if t['radius'] in ['0.02','0.05','0.10']:
                print(t['radius'],t['delta_min'],t['pairs_excluded_from'],t['nonvacuous'],flush=True)
    # Independent refinement / precision check on the flagship strict margin.
    refinements = []
    for precision, cells in [(128,1024), (192,4096), (256,8192)]:
        ctx.prec = precision
        c = constants('0.34', cells)
        v = margin(c,3,'0.49','0.02')
        assert v > 2
        refinements.append(dict(bits=precision,cells=cells,margin=str(v)))
    results['refinement_check'] = refinements
    ctx.prec = 192
    c = constants('0.34')
    ka = analytic_upper(c)
    assert ka['K'] < 21
    assert margin(c,4,'0.49','0.02','21') > 7
    results['independent_analytic_corollary'] = dict(
        status='No archived upper K used; relies on classical explicit formula and Rosser--Schoenfeld psi bound',
        **{k:str(v) for k,v in ka.items()}, K_rounded_up='21',
        rows=table(c,'21'), flagship_margin=str(margin(c,4,'0.49','0.02','21')))
    # Anchored variant: the external count is published by Platt--Trudgian.
    anchored_rows=[]
    for delta in ['0.20','0.30','0.40','0.45','0.49']:
        n=next(n for n in range(1,20) if anchored_margin(c,n,delta,'0.02')>0)
        anchored_rows.append(dict(delta_min=delta, pairs_excluded_from=n,
                                 margin=str(anchored_margin(c,n,delta,'0.02'))))
    results['anchored_corollary']=dict(
        status='Conditional on K=4; uses published N(H) and verification below H',
        N_H=12363153437138, center_offset_interval=['0.02','0.15'], radius='0.02',
        rows=anchored_rows,
        independent_K21_three_pair_margin=str(anchored_margin(c,3,'0.49','0.02',K='21')))
    # Integer pair counts improve the anchored estimate enough to dispense with K=4.
    c30=constants('0.30')
    k30=analytic_upper(c30)['K']
    v30=anchored_integer_margin(c30,2,'0.49','0.01','0.02','36')
    assert k30<36 and v30>1
    checks=[]
    for precision,cells in [(128,1024),(192,4096),(256,8192)]:
        ctx.prec=precision
        cc=constants('0.30',cells)
        vv=anchored_integer_margin(cc,2,'0.49','0.01','0.02','36')
        assert vv>1
        checks.append(dict(bits=precision,cells=cells,margin=str(vv)))
    results['anchored_integer_independent_corollary']=dict(
        status='No archived K: analytic upper plus published N(H) and RH below H',
        S='0.30',radius='0.01',center_offset_interval=['0.01','0.02'],
        delta_min='0.49',pairs_excluded_from=2,K_analytic=str(k30),K_rounded_up='36',
        margin=str(v30),refinement_checks=checks)
    target = Path(__file__).with_suffix('.json')
    target.write_text(json.dumps(results, indent=2),encoding='utf-8')
    print(target)


if __name__ == '__main__':
    main()
