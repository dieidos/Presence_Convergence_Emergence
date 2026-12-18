# Numerical inequalities of the low range and of the straddle regime of Λ₂, in balls (Arb).
#
# Lean statements addressed:
#   LowCentres.low_certificate   : hypotheses `hnear` and `hfar`
#   Straddle.straddle_numeric    : hypotheses `hκa`, `hκb`, `hnum`
#   Synthesis.straddle_both_high  : case B of the straddle regime (Theorem W at both centres)
#
# Two sets of constants: t_G = 28.2695 with G₀ = G(t_G) in balls; t_G = 28 with G₀ = 33, the
# constants proved in Lean (`LambdaHyp.gap_rs`, `ThetaGap.trudG_28_le`, `trudG_antitone`).
#
# Inputs: S = 217/256, H = 3 000 175 332 800, ν = nuTrudgian, t_G = 28.2695,
# G₀ = G(t_G) (G decreases), κ = 6, a_ψ = |ψ(1/4)|, and B(S) taken from the certificate
# `lambda2_derived.json` (certified upper bound in balls, primes up to 10⁸ and tail).
#
# This script proves nothing in Lean: it computes, in ball arithmetic, both sides of
# each inequality and says whether the inequality is certified. Usage: python lambda2_low_straddle.py
#   -> lambda2_low_straddle.json
import json
import os
import sys

from flint import arb, ctx, fmpq

ctx.prec = 200

S = arb(217) / 256
S2 = S * S
H = arb(3000175332800)
PI = arb.pi()
KAPPA = 6


def nu(t):
    """nuTrudgian (as in the Lean development)."""
    return (1 / (2 * PI)) * ((t + 1) / (2 * PI)).log() + 2 * (
        arb("0.112") * (t + 1).log() + arb("0.278") * (t + 1).log().log() + arb("2.51")) + 1


def E_trudgian(T):
    return arb("0.112") * T.log() + arb("0.278") * T.log().log() + arb("2.51")


def G(T):
    return 4 * PI * E_trudgian(T) / (T / (2 * PI)).log()


def upper(x):
    """Floating upper bound of a ball."""
    return arb(x.upper())


def lower(x):
    return arb(x.lower())


def s_nu(d, N=60):
    """Upper bound of Σ_n ν(H+n)(1 + 2(d+n)²/S²) e^{-(d+n)²/S²}.

    Terms 0..N-1 in balls; tail: for n ≥ N, T_{n+1}/T_n ≤ q, with
    q = 4 e^{-(2(d+N)+1)/S²} (ν(t+1)/ν(t) ≤ 2 and the ratio of the polynomials ≤ 2 as soon as d+n ≥ 3)."""
    tot = arb(0)
    last = None
    for n in range(N + 1):
        x = d + n
        last = nu(H + n) * (1 + 2 * x * x / S2) * (-(x * x) / S2).exp()
        if n < N:
            tot += last
    q = 4 * (-(2 * (d + N) + 1) / S2).exp()
    assert q.upper() < 0.5
    tail = last / (1 - q)
    return upper(tot + tail)


def psi_quarter_abs():
    # |ψ(1/4)| = γ_E + π/2 + 3 log 2
    return arb.const_euler() + PI / 2 + 3 * arb(2).log()


def erfc(x):
    return arb(x).erfc()


def fine(a, e, x):
    return (x / (2 * PI)).log() - 1 / x - ((x / 2).log() - 1 / x + a + 1) * e


def K0():
    # K₀ = Σ_j 1/((j+1)(j+1/4)) = (ψ(1) − ψ(1/4)) / (3/4)
    return (arb(1).digamma() - (arb(1) / 4).digamma()) / (arb(3) / 4)


def wlow(c, B0):
    """Lower bound of Theorem W at centre c (Fine.theorem_W_fine)."""
    x = c - KAPPA * S
    return S / (2 * PI.sqrt()) * (fine(psi_quarter_abs(), erfc(KAPPA), x) - 2 * B0)         - 2 * ((arb(1) / 4 - c * c) / S2).exp()


def compute(tG_txt, G0, B0, source_G0):
    tG = arb(tG_txt)
    out = {'tG': tG_txt, 'G0_upper': G0.str(12), 'G0_source': source_G0}

    Rn = (tG + G0) ** 2 + (tG + 2 * G0 + 1) ** 2
    Rf = (2 * tG + G0) ** 2 + (tG + 2 * G0 + 1) ** 2
    out['Rn'] = Rn.str(12)
    out['Rf'] = Rf.str(12)
    c_near = 4 * (8 * (1 / (4 * S2)).exp() * (1 + (2 * S2 + arb(1) / 4) / S2))
    c_far = 4 * (8 * (1 / (4 * S2)).exp() * (1 + (2 * H * H + arb(1) / 4) / S2))
    rhs_near = (arb(-1)).exp() * (-Rn / S2).exp() / (2 * S2 + Rn)
    rhs_far = (-Rf / S2).exp() * (1 - (-2 / S).exp()) ** 2 / 8

    d_min = int(float((tG + 2 * G0 + 1).upper())) + 2
    chosen = None
    for d in range(d_min, d_min + 200):
        sn = s_nu(arb(d))
        ok_near = (c_near * sn).upper() <= rhs_near.lower()
        ok_far = (c_far * sn).upper() <= rhs_far.lower()
        if ok_near and ok_far:
            chosen = d
            break
    assert chosen is not None, 'no d passes'
    d = arb(chosen)
    sn = s_nu(d)
    out['d'] = chosen
    out['constraints'] = {'S <= d': bool(S.upper() <= chosen),
                          'tG + 2 G0 + 1 <= d': bool((tG + 2 * G0 + 1).upper() <= chosen)}
    out['hnear'] = {'log_left': (c_near * sn).log().str(10), 'log_right': rhs_near.log().str(10),
                    'certified': bool((c_near * sn).upper() <= rhs_near.lower())}
    out['hfar'] = {'log_left': (c_far * sn).log().str(10), 'log_right': rhs_far.log().str(10),
                   'certified': bool((c_far * sn).upper() <= rhs_far.lower())}

    # --- straddle regime ---
    # κb: lower bound at the low centre (Straddle.k_low_lower)
    kb = rhs_far - c_near * sn
    out['kappa_b'] = {'log': kb.log().str(10), 'positive': bool(kb.lower() > 0)}
    # κa: lower bound at the high centre, at the bottom of the range, a = H − d (the bracket increases with the centre)
    a = H - d
    x = a - KAPPA * S
    brk = fine(psi_quarter_abs(), erfc(KAPPA), x) - 2 * B0
    ka = S / (2 * PI.sqrt()) * brk - 2 * ((arb(1) / 4 - a * a) / S2).exp()
    out['kappa_a_at_H_minus_d'] = {'value': ka.str(12), 'positive': bool(ka.lower() > 0),
                                   'condition 2 <= a - kappa S': bool(x.lower() >= 2)}
    # upper bound at the middle, for the smallest gap h₀ = ((H − d) − c₀)/2, c₀ = 0.96 H;
    # |m| ≤ H + h and the product E(h)·K(h) decreases in h for h ≥ h₀ (paper argument).
    c0 = arb(96) / 100 * H
    h0 = (a - c0) / 2
    k0 = K0()
    Kbar = (2 * (1 / (4 * S2)).exp() + (1 / (2 * PI)) * (((2 + k0) + k0 * (H + h0)) * (PI * S2).sqrt()
                                   + k0 * S * (2 * PI * S2).sqrt())
            + S / (2 * PI.sqrt()) * abs(PI.log()) + S / PI.sqrt() * B0)
    log_lhs = 2 * (-(h0 * h0) / S2 + Kbar.log())
    log_rhs = (ka * kb).log()
    out['hnum_at_h0'] = {'c0': '0.96 H', 'h0': h0.str(12), 'K0': k0.str(10), 'middle_upper': Kbar.str(10),
                         'log_left': log_lhs.str(10), 'log_right': log_rhs.str(10),
                         'certified': bool(log_lhs.upper() <= log_rhs.lower())}
    # case B (Synthesis.straddle_both_high): low centre far from zero, |m − h| ≥ H − d − 2S;
    # Theorem W at both centres; wlow increases with the centre, so its minimum is at H − d − 2S.
    wb = wlow(a - 2 * S, B0)
    log_rhs_B = (ka * wb).log()
    out['case_B'] = {'wlow_at_H_minus_d_minus_2S': wb.str(12), 'positive': bool(wb.lower() > 0),
                    'log_right': log_rhs_B.str(10),
                    'certified': bool(log_lhs.upper() <= log_rhs_B.lower())}
    out['all_certified'] = all([out['hnear']['certified'], out['hfar']['certified'],
                                out['kappa_b']['positive'], out['kappa_a_at_H_minus_d']['positive'],
                                out['hnum_at_h0']['certified'], out['case_B']['positive'],
                                out['case_B']['certified']])
    return out


def main():
    here = os.path.dirname(os.path.abspath(__file__))
    cert = json.load(open(os.path.join(here, 'lambda2_derived.json'), encoding='utf-8'))
    row = [r for r in cert if r.get('S') == '217/256'][0]
    B0 = upper(arb(row['B0']))            # certified upper bound of B(217/256)
    out = {'S': '217/256', 'H': '3000175332800', 'kappa': KAPPA, 'B0_upper': B0.str(14),
           # G₀ = G(t_G) in balls (G decreases, paper argument)
           'ball_computation': compute("28.2695", upper(G(arb("28.2695"))), B0, 'G(28.2695) in balls'),
           # the constants proved in Lean: ZeroGap at t_G = 28 (LambdaHyp.gap_rs),
           # G(t) ≤ 33 for t ≥ 28 (ThetaGap.trudG_28_le and EmergenceBound.trudG_antitone)
           'lean_constants': compute("28", arb(33), B0, 'trudG_28_le, trudG_antitone')}
    out['all_certified'] = out['ball_computation']['all_certified'] and out['lean_constants']['all_certified']
    text = json.dumps(out, ensure_ascii=False, indent=2)
    io_path = os.path.join(here, 'lambda2_low_straddle.json')
    with open(io_path, 'w', encoding='utf-8') as f:
        f.write(text + '\n')
    sys.stdout.buffer.write((text + '\n').encode('utf-8'))


if __name__ == '__main__':
    main()
