"""Enclose the exact extra-centre boundary at step 73 and separate rational inputs."""
import os, sys; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # local modules under python -I

from fractions import Fraction
import json
from flint import acb, arb, ctx, fmpq
from verify import prime_terms, scheduled_radius, trace


def ball(x):
    f = Fraction(x)
    return arb(fmpq(f.numerator,f.denominator))


def arch_left_sum(c, h):
    S = arb(2)
    limit = S*h
    dx = 2*limit/(h**5)
    T = min(h,12)
    bound_phi = 5+2*arb(h).log()

    def phi(z):
        w = acb(0,1)*z/2
        a, b = acb(1)/4+w, acb(1)/4-w
        return arb(h).log()-( (a+h).digamma()-a.digamma()
                              +(b+h).digamma()-b.digamma() )/2

    def integrand(t,analytic):
        z = c+S*t
        if analytic and not abs(z.imag) < ball("1/2"):
            return acb(arb.nan())
        return (-t*t).exp()*phi(z)

    integral = S*acb.integral(integrand,-T,T,abs_tol=arb(2)**(-80),rel_tol=arb(2)**(-80))
    if not integral.is_finite() or not integral.imag.contains(0):
        raise ArithmeticError("finite real integral not enclosed")
    outside = S*bound_phi*arb.pi().sqrt()*arb(T).erfc()
    # ||g''|| <= 6/S², ||g'|| <= 2/S, ||phi'|| <= 9 and ||phi''|| <= 33.
    second = 6*bound_phi/S**2+36/S+33
    trapezoid_error = (2*limit)*dx**2*second/12
    endpoint_term = dx/2 * arb(-h*h).exp() * (phi(c-limit)-phi(c+limit))
    return (integral.real + endpoint_term.real
            + arb(0,(outside+trapezoid_error).upper()))/(2*arb.pi())


def main():
    ctx.prec = 160
    h = 74
    weights = prime_terms(81)
    def at(c):
        return trace(c, arch_left_sum(c,h),
                     sum((w*(c*u).cos() for u,w in weights),arb(0)))
    gram = (-arb(49)/16).exp()
    q = at(arb(14))+at(arb(21))-2*gram*at(ball("35/2"))
    radius = scheduled_radius(73)
    slope = (2+2*gram)/(arb.pi().sqrt()*h)
    boundary = (q-radius)/slope
    # Starting with adjacent integers, bracket the *whole ball* by Farey neighbours.
    n = int(boundary.lower().floor().unique_fmpz())
    left,right = Fraction(n),Fraction(n+1)
    assert boundary > ball(left) and boundary < ball(right)
    while True:
        middle = Fraction(left.numerator+right.numerator,left.denominator+right.denominator)
        if boundary > ball(middle):
            left = middle
        elif boundary < ball(middle):
            right = middle
        else:
            break
    assert right.numerator*left.denominator-left.numerator*right.denominator == 1
    assert q>radius and slope>0
    print(json.dumps(dict(width="2",step=73,centres=["14","21"],coefficients=["1","-1"],
                          centre_q=q.str(18),radius=radius.str(18),slope=slope.str(18),
                          absolute_boundary=boundary.str(18),farey=[str(left),str(right)],
                          max_denominator_excluded=left.denominator+right.denominator-1),
                     indent=2))


if __name__ == "__main__":
    main()
