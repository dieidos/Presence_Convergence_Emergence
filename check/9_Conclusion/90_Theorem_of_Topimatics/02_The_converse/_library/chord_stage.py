"""Predict a sufficient cutoff to read again the signs of the chord of the zero."""
import argparse
from fractions import Fraction
import json
from pathlib import Path
import sys

from flint import acb, arb, ctx
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I
from absolute_zero import receive
from verify import EulerMaclaurin, ORDER, rational

sys.path.insert(0, str(Path(__file__).resolve().parent))
from certify_cell_by_euler import prime_jet, prime_tail
from jet_and_recurrence_count_two import jet_at_offset


def endpoint_reserves(h, heights, with_sign=False):
    """Enclose |zeta| at these rational heights with one shared prime jet."""
    degree,limit = 120,200000
    ctx.prec,ctx.cap = 384,degree+1
    c = acb(arb(1)/2,rational(h))
    anchor = acb(20,rational(h))
    offsets = [height-h for height in heights]
    if any(not abs(c-anchor+acb(0,rational(offset)))+arb(1)/4 < 32 for offset in offsets):
        return None
    poly,powers,psi = prime_jet(anchor,limit,degree)
    tail = prime_tail(limit,psi)
    rows = []
    for offset in offsets:
        z,_ = jet_at_offset(poly,anchor,c,rational(offset),tail,degree)
        lower = abs(z).lower()
        if not lower > 0:
            return None
        d = Fraction(1)
        while not rational(d) < lower:
            d /= 2
        s = acb(arb(1)/2,rational(h+offset))
        rising = acb(1)
        for j in range(2*ORDER):
            rising *= s+j
        coef = 4*abs(rising)/((2*arb.pi())**(2*ORDER)*(2*ORDER-arb(1)/2))
        upper = int(coef.upper().ceil().unique_fmpz())
        rows.append(dict(height=str(h+offset),reserve=str(d),coefficient=str(upper)))
        if with_sign:
            g = s*(s-1)*(s/2).gamma()*(-s*arb.pi().log()/2).exp()/2
            projected = (g/abs(g)*z).real
            if not (projected > 0 or projected < 0):
                return None
            rows[-1]["pilot_sign"] = 1 if projected > 0 else -1
    return rows, dict(degree=degree,prime_cutoff=limit,prime_powers=powers)


def plan_for(rows):
    # At Re(s)=1/2, N^(-(2m-1/2)) <= N^(-(2m-1)) for N >= 1.
    exponent = 2*ORDER-1
    n = 1
    while any(4*int(row["coefficient"]) >= Fraction(row["reserve"])*n**exponent for row in rows):
        n *= 2
    return dict(endpoints=rows,cutoff=n,exponent=exponent)


def predict(rank, halves=False):
    ctx.prec = 128
    ordinal = receive(rank,16384)
    key = "half_chord_rank" if halves else "chord_stage_rank"
    act = dict(request={key:rank}, ordinal=ordinal, state="undecided")
    if ordinal["state"] != "received":
        return act
    disk = ordinal["disk"]
    h,r = (Fraction(disk[k]) for k in ("height","radius"))
    heights = (h-r,h,h+r) if halves else (h-r,h+r)
    receipt = endpoint_reserves(h, heights, with_sign=halves)
    if receipt is None:
        return act
    rows, jet = receipt
    if halves:
        signs = [row.pop("pilot_sign") for row in rows]
        if signs[0] == signs[-1]:
            return act
        act.update(state="stage_announced", pilot_signs=signs, jet=jet,
                   probes=[plan_for(rows[:2]),plan_for(rows[1:])])
        return act
    act.update(state="stage_announced", **plan_for(rows), jet=jet)
    return act


def execute(plan):
    n = plan["cutoff"]
    results = []
    for row in plan["endpoints"]:
        d = Fraction(row["reserve"])
        if not 4*int(row["coefficient"]) < d*n**plan["exponent"]:
            raise ArithmeticError("cutoff insufficient for the reserve")
        # Refining arithmetic at fixed N only reduces numerical rounding.
        bits = 128
        while True:
            ctx.prec = bits
            em = EulerMaclaurin(n)
            s = acb(arb(1)/2,rational(row["height"]))
            g = s*(s-1)*(s/2).gamma()*(-s*arb.pi().log()/2).exp()/2
            main, err = em.sum_and_error(s)
            projected = (g/abs(g)*main).real
            if projected.is_finite() and 2*projected.rad() < rational(d)/4 and err < rational(d)/4:
                break
            bits *= 2
        enclosed = projected+arb(0,err.upper())
        sign = 1 if enclosed > 0 else -1 if enclosed < 0 else 0
        results.append(dict(height=row["height"],bits=bits,sign=sign,value=str(enclosed)))
    if [v["sign"] for v in results] not in ([1,-1],[-1,1]):
        raise ArithmeticError("the follow-up contradicts the chord of the ordinal verification rectangle")
    return dict(cutoff=n,endpoints=results,state="opposite_signs")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rank",type=int,nargs="?")
    parser.add_argument("--execute",action="store_true")
    parser.add_argument("--half-chord",action="store_true")
    args = parser.parse_args()
    print(json.dumps(execute(json.load(sys.stdin)) if args.execute else predict(args.rank,args.half_chord)))
