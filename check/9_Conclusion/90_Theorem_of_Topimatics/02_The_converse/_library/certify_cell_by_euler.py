"""Count zeros locally using a finite jet generated from prime powers (python-flint)."""

import argparse
import json
from fractions import Fraction
from math import isqrt

from flint import acb, acb_poly, acb_series, arb, ctx


def rational(x):
    q = Fraction(x)
    return arb(q.numerator) / q.denominator


def prime_powers(limit):
    prime = bytearray(b"\x01") * (limit + 1)
    prime[:2] = b"\0\0"
    for p in range(2, isqrt(limit) + 1):
        if prime[p]:
            prime[p*p::p] = bytes((limit - p*p)//p + 1)
    for p in range(2, limit + 1):
        if prime[p]:
            n, k = p, 1
            while n <= limit:
                yield n, k
                n, k = n*p, k+1


def prime_jet(anchor, limit, degree):
    coeff = [acb(0) for _ in range(degree + 1)]
    inverses = [arb(1)/j for j in range(1, degree+1)]
    count = 0
    psi = arb(0)
    for n, k in prime_powers(limit):
        count += 1
        minus_log = -arb(n).log()
        psi -= minus_log/k
        term = (anchor * minus_log).exp()/k
        coeff[0] += term
        for j, inv in enumerate(inverses, 1):
            term = (term * minus_log) * inv
            coeff[j] += term
    prec = degree+1
    series = acb_series(coeff, prec=prec).exp()
    polynomial = series * acb_series([anchor-1, 1], prec=prec)
    return acb_poly(polynomial.coeffs()), count, psi


def prime_tail(limit, psi):
    # sigma=11 on the anchor's small circle. Partial summation with theta(x) <= x log 4 and psi(t) <= theta_X t.
    x = arb(limit)
    elementary = x**(-10)/10
    if limit < 8:
        return elementary
    log_x = x.log()
    theta_x = arb(4).log()*(1+log_x/(arb(2).log()*x.sqrt()))
    arithmetic = x**(-11)*(11*theta_x*x/10-psi)/log_x
    return arithmetic if arithmetic < elementary else elementary


def large_circle_bound(anchor):
    # Euler–Maclaurin for f=(s-1) zeta(s) on |s-anchor|<=32.
    # Re(anchor)=20; Re(s)>=-12. Eight Bernoulli terms, remainder of order 16.
    cutoff = arb(16)
    modulus = abs(anchor) + 32
    factor = modulus + 1
    rising_bound = modulus + 16
    finite_sum = sum(arb(n)**12 for n in range(1,16))
    bernoulli_sum = sum(4 * rising_bound**(2*k-1) * cutoff**(13-2*k)
                        / arb(6)**(2*k) for k in range(1,9))
    remainder = 4 * rising_bound**16 * cutoff**(-3) / (arb(6)**16 * 3)
    return cutoff**13 + factor*(finite_sum+cutoff**12/2+bernoulli_sum+remainder)


def truncation_errors(anchor, length, tail, degree):
    if not length < 32:
        raise ValueError("Outside Taylor cover")
    ratio = length/32
    analytic_error = large_circle_bound(anchor)*ratio**(degree+1)/(1-ratio)
    # On radius 9 we have Re(s)>=11. Bound both exponential factors directly.
    euler_error = ((abs(anchor-1)+9) * (arb(1)/10).exp() * tail.exp() * tail
                   * sum((length/9)**j for j in range(degree+1)))
    return euler_error, analytic_error


def decide(poly, anchor, real, height, radius, tail, degree):
    center = acb(rational(real), rational(height))
    d = rational(radius)
    if not d > 0:
        raise ValueError("Nonpositive disk radius")
    shift = center - anchor
    euler_error, analytic_error = truncation_errors(anchor, abs(shift)+d, tail, degree)
    error = euler_error + analytic_error
    local = poly(acb_poly([shift, 1]))
    weights = [abs(local[j])*d**j for j in range(degree+1)]
    rest = sum(weights[2:])
    margins = [weights[0]-weights[1]-rest-error, weights[1]-weights[0]-rest-error]
    count = next((k for k, margin in enumerate(margins) if margin > 0), None)
    return dict(center=[real,height], radius=radius, count_with_multiplicity=count,
                count_zero_margin=str(margins[0].str(12)), count_one_margin=str(margins[1].str(12)),
                euler_error=str(euler_error.str(8)), taylor_error=str(analytic_error.str(8)))


def answer(poly, anchor, request, tail, degree):
    real,height,radius = request.split(",")
    cover_radius = str(Fraction(radius) + abs(Fraction(real)-Fraction(1,2)))
    if Fraction(height) <= Fraction(cover_radius):
        raise ValueError("The closed mirror cover must lie in the upper half-plane")
    original = decide(poly, anchor, real, height, radius, tail, degree)
    cover = decide(poly, anchor, "1/2", height, cover_radius, tail, degree)
    counts = original["count_with_multiplicity"], cover["count_with_multiplicity"]
    verdict = "fixed" if counts == (1,1) else ("empty" if counts[0] == 0 else "undecided")
    chord = chord_signs(poly, anchor, real, height, radius, tail, degree)
    chord_verdict = "undecided"
    if counts[0] == 1:
        if chord == []:
            chord_verdict = "displaced"
        elif all(chord):
            chord_verdict = "fixed" if chord[0] != chord[1] else "displaced"
    if verdict == "fixed" and chord_verdict == "displaced":
        raise ArithmeticError("Cover and chord disagree")
    if verdict == "undecided":
        verdict = chord_verdict
    return dict(request=original, generated_cover=cover, chord_signs=chord,
                chord_verdict=chord_verdict, verdict=verdict)


def chord_signs(poly, anchor, real, height, radius, tail, degree):
    # On the critical line xi is real. Interior roots are counted by sign parity.
    square = Fraction(radius)**2 - (Fraction(real)-Fraction(1,2))**2
    if square <= 0:
        return []
    span = rational(str(square)).sqrt()
    signs = []
    for t in (rational(height)-span, rational(height)+span):
        s = acb(arb(1)/2,t)
        z = s-anchor
        delta = sum(truncation_errors(anchor,abs(z),tail,degree))
        pad = arb(0,delta.upper())
        f = poly(z) + acb(pad,pad)
        xi = s*f*(s/2).gamma()*(-s*arb.pi().log()/2).exp()/2
        if not xi.imag.contains(0):
            raise ArithmeticError("Real-axis symmetry failed")
        signs.append(1 if xi.real > 0 else -1 if xi.real < 0 else 0)
    return signs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("height", help="Rational imaginary part of the Taylor anchor")
    parser.add_argument("disks", nargs="+", help="Real,imaginary,radius (rationals)")
    parser.add_argument("--cutoff", type=int, default=200000)
    parser.add_argument("--degree", type=int, default=120)
    args = parser.parse_args()
    if args.degree < 1 or args.cutoff < 2:
        parser.error("degree >= 1 and cutoff >= 2 required")
    ctx.prec, ctx.cap = 384, args.degree+1
    anchor = acb(20, rational(args.height))
    poly, n, psi = prime_jet(anchor, args.cutoff, args.degree)
    tail = prime_tail(args.cutoff, psi)
    disks = [answer(poly, anchor, disk, tail, args.degree) for disk in args.disks]
    print(json.dumps(dict(anchor=["20",args.height], degree=args.degree, cutoff=args.cutoff,
                          bits=ctx.prec, prime_powers=n, psi_at_cutoff=psi.str(12),
                          log_tail=tail.str(12), disks=disks), indent=2))


if __name__ == "__main__":
    main()
