"""Replay the fixed signed request g_{2,14} - g_{2,21} using python-flint."""

import json
from math import isqrt

import flint
from flint import acb, arb, ctx


def prime_powers(cutoff):
    """Yield (p^j, p) for the inclusive cutoff used by QCalc(N+1)."""
    sieve = bytearray([1]) * (cutoff + 1)
    for p in range(2, cutoff + 1):
        if sieve[p]:
            for composite in range(p * p, cutoff + 1, p):
                sieve[composite] = 0
            power = p
            while power <= cutoff:
                yield power, p
                power *= p


def prime_terms(cutoff):
    # Fixed width S=2 gives exp(-log(q)^2).
    return [(arb(q).log(), arb(p).log() * (-arb(q).log() ** 2).exp() / arb(q).sqrt())
            for q, p in prime_powers(cutoff)]


def prime_radius(cutoff):
    log_n = arb(cutoff).log()
    kappa = 2 * log_n - arb(1) / 2
    if cutoff < 8 or not kappa > 0:
        raise ValueError("primeRadiusClosed requires N >= 8 and kappa > 0")
    psi = sum((arb(p).log() for _, p in prime_powers(cutoff)), arb(0))
    theta = arb(4).log() * (1 + log_n / (arb(2).log() * arb(cutoff).sqrt()))
    weight = (-log_n ** 2).exp() / arb(cutoff).sqrt()
    return -psi * weight + theta * cutoff * weight * (1 + 1 / kappa)


def arch_outside(centre, span):
    return ((6 + abs(centre)) * 2 * arb.pi().sqrt() * arb(span).erfc()
            + 4 * arb(-span ** 2).exp())


def arch_integral(centre, span):
    def integrand(z, analytic):
        # Both digammas are meromorphic. Arb returns a non-finite enclosure at a pole.
        iz = acb(0, 1) * z / 2
        phi = ((acb(1) / 4 + iz).digamma() + (acb(1) / 4 - iz).digamma()) / 2
        return (-((z - centre) / 2) ** 2).exp() * phi

    integral = acb.integral(integrand, centre - 2 * span, centre + 2 * span)
    if not integral.is_finite() or not integral.imag.contains(0):
        raise ArithmeticError("Acb failed to enclose the real archimedean integral")
    return (integral.real + arb(0, arch_outside(centre, span).upper())) / (2 * arb.pi())


def trace(centre, arch, prime_sum):
    pole = 2 * ((arb(1) / 4 - centre ** 2) / 4).exp() * (centre / 4).cos()
    return pole + arch - (arb.pi().log() + 2 * prime_sum) / arb.pi().sqrt()


def signed_volume(trace_at):
    # Q = W(14,14) + W(21,21) - 2*W(14,21), with the polarisation weight.
    return (trace_at(arb(14)) + trace_at(arb(21))
            - 2 * (-arb(49) / 16).exp() * trace_at(arb(35) / 2))


def oracle(cutoff, span, bits):
    ctx.prec = bits
    terms = prime_terms(cutoff)
    tail = prime_radius(cutoff)

    def trace_at(c):
        prime_sum = sum((weight * (c * log_q).cos() for log_q, weight in terms), arb(0))
        return trace(c, arch_integral(c, span), prime_sum + arb(0, tail.upper()))

    return signed_volume(trace_at)


def independent_check():
    """Real interval rectangles and a separate elementary prime-tail bound."""
    ctx.prec = 128
    cutoff, span, cells, order = 128, 5, 256, 256
    log_n = arb(cutoff).log()
    kappa = 2 * log_n - arb(1) / 2
    tail = (log_n / 2 - log_n ** 2).exp() * (log_n / kappa + 1 / kappa ** 2)

    # Independent factorisation by trial division; Lambda(q)=log(p) only at powers of p.
    weights = []
    for q in range(2, cutoff + 1):
        p = next((d for d in range(2, isqrt(q) + 1) if q % d == 0), q)
        rest = q
        while rest % p == 0:
            rest //= p
        if rest == 1:
            lq = arb(q).log()
            weights.append((lq, arb(p).log() / arb(q).sqrt() * (-lq ** 2).exp()))

    shifts = [arb(j) + arb(1) / 4 for j in range(order + 1)]
    log_order = arb(order + 1).log()

    def phi_m(r):
        r2 = (r / 2) ** 2
        return log_order - sum((u / (u ** 2 + r2) for u in shifts), arb(0))

    def trace_at(c):
        lo = c - 2 * span
        step = arb(4 * span) / cells
        if not lo > 0:
            raise ValueError("phi_m is used on increasing positive arguments")
        left_value = phi_m(lo)
        integral = arb(0)
        for i in range(cells):
            left, right = lo + i * step, lo + (i + 1) * step
            right_value = phi_m(right)
            envelope = left_value.union(right_value)
            envelope += arb(0, ((2 + right) / (order + 1)).upper())
            interval = left.union(right)
            integral += step * (-((interval - c) / 2) ** 2).exp() * envelope
            left_value = right_value
        arch = (integral + arb(0, arch_outside(c, span).upper())) / (2 * arb.pi())
        prim = sum((w * (c * lq).cos() for lq, w in weights), arb(0))
        return trace(c, arch, prim + arb(0, tail.upper()))

    return signed_volume(trace_at)


def scheduled_radius(rank, centre_bound=35):
    cutoff, order, extent, cells = rank + 8, rank, 2 * (rank + 1), (rank + 1) ** 5
    sqrt_pi, sqrt_two_pi = arb.pi().sqrt(), (2 * arb.pi()).sqrt()
    # centreBound: the sum of the absolute values of the named centres, |14|+|21|=35; massW sums four positive polarisation weights.
    mass = 2 + 2 * (-arb(49) / 16).exp()
    lip = arb(2 * extent) / 4 * (5 * (order + 1)) + 10
    arch = (((2 + centre_bound) * 2 * sqrt_pi + 4 * sqrt_two_pi) / (order + 1)
            + 5 * (order + 1) * (-arb(extent ** 2) / 8).exp() * 2 * sqrt_two_pi
            + lip * (2 * extent) ** 2 / cells) / (2 * arb.pi())
    return mass * (2 * prime_radius(cutoff) / sqrt_pi + arch)


def main():
    coarse = oracle(32, 5, 96)
    refined = oracle(256, 8, 160)
    other = independent_check()
    ctx.prec = 160
    radius = scheduled_radius(73)
    gap = refined - 2 * radius
    if not (coarse.overlaps(refined) and refined.rad() < coarse.rad()
            and other.contains(refined) and other > 0 and gap > 0):
        raise ArithmeticError("The independent enclosures or the strict verdict bound failed")
    print(json.dumps({
        "python_flint": flint.__version__,
        "S": 2, "centres": [14, 21], "coefficients": [1, -1],
        "oracle": [
            {"N": 32, "half_width_in_S": 5, "bits": 96, "Q": coarse.str(17)},
            {"N": 256, "half_width_in_S": 8, "bits": 160, "Q": refined.str(23)},
        ],
        "independent_rectangles": {
            "N": 128, "half_width_in_S": 5, "bits": 128,
            "cells": 256, "digamma_order": 256, "Q": other.str(12),
        },
        "lean_schedule": {"m": 73, "N": 81, "M": 73, "R": 148, "n": 74 ** 5},
        "closedQRadius": radius.str(15), "Q_minus_twice_radius": gap.str(15),
        "verdict_at_step": "positive",
    }, indent=2))


if __name__ == "__main__":
    main()
